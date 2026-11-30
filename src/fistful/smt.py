"""Bitwuzla SMT backend for best abstract transformer synthesis and verification.

Implements:
  - Proposition 3.3 & Section 3.3.1 (Quantifier-free SMT synthesis of f#_best(A)
    for KnownBits, UConstRange, and SConstRange using Bitwuzla)
  - Definition 3.9 (Sequential best per-instruction transformer pat#_seq(A))
  - Poison-oblivious LLVM bitvector semantics (Footnote 1)
  - Independent SMT soundness auditor for lookup-table entries
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import bitwuzla as bz

from .domains import (
    DomainKind,
    DomainVal,
    KnownBits,
    SConstRange,
    UConstRange,
    bitmask,
    domain_bottom,
    domain_top,
    signed_max,
    signed_min,
    to_signed,
    to_unsigned,
)
from .ir import NodeType, Op, Pattern, PatternBuilder, op_arg_types, op_result_type


@dataclass
class SynthResult:
    output: DomainVal
    timed_out: bool = False
    smt_queries: int = 0


class BitwuzlaEncoder:
    """Encodes SSA Patterns and abstract domain constraints into Bitwuzla terms."""

    def __init__(self, tm: bz.TermManager, width: int) -> None:
        self.tm = tm
        self.width = width
        self.bvN = tm.mk_bv_sort(width)
        self.bv1 = tm.mk_bv_sort(1)
        self.zeroN = tm.mk_bv_zero(self.bvN)
        self.oneN = tm.mk_bv_one(self.bvN)
        self.widthN = tm.mk_bv_value(self.bvN, width)
        self.one1 = tm.mk_bv_one(self.bv1)
        self.zero1 = tm.mk_bv_zero(self.bv1)
        self.true = tm.mk_true()
        self.false = tm.mk_false()

    def sort_for(self, ty: NodeType) -> bz.Sort:
        return self.bv1 if ty is NodeType.BOOL else self.bvN

    def width_for(self, ty: NodeType) -> int:
        return 1 if ty is NodeType.BOOL else self.width

    def bv_const(self, val: int, width: int) -> bz.Term:
        sort = self.bv1 if width == 1 else (self.bvN if width == self.width else self.tm.mk_bv_sort(width))
        return self.tm.mk_bv_value(sort, to_unsigned(val, width))

    def mk_and(self, terms: list[bz.Term]) -> bz.Term:
        if not terms:
            return self.true
        acc = terms[0]
        for t in terms[1:]:
            acc = self.tm.mk_term(bz.Kind.AND, [acc, t])
        return acc

    def encode_membership(self, term: bz.Term, aval: DomainVal) -> bz.Term:
        """Return formula `term ∈ γ(aval)`."""
        if aval.is_bottom:
            return self.false
        if aval.is_top:
            return self.true
        w = aval.width
        if isinstance(aval, KnownBits):
            clauses: list[bz.Term] = []
            if aval.zeros:
                z = self.bv_const(aval.zeros, w)
                zero = self.bv_const(0, w)
                clauses.append(
                    self.tm.mk_term(bz.Kind.EQUAL, [self.tm.mk_term(bz.Kind.BV_AND, [term, z]), zero])
                )
            if aval.ones:
                o = self.bv_const(aval.ones, w)
                clauses.append(
                    self.tm.mk_term(bz.Kind.EQUAL, [self.tm.mk_term(bz.Kind.BV_AND, [term, o]), o])
                )
            return self.mk_and(clauses)

        if isinstance(aval, UConstRange):
            lo = self.bv_const(aval.lo, w)
            hi = self.bv_const(aval.hi, w)
            return self.tm.mk_term(
                bz.Kind.AND,
                [
                    self.tm.mk_term(bz.Kind.BV_UGE, [term, lo]),
                    self.tm.mk_term(bz.Kind.BV_ULE, [term, hi]),
                ],
            )

        if isinstance(aval, SConstRange):
            lo = self.bv_const(aval.lo, w)
            hi = self.bv_const(aval.hi, w)
            return self.tm.mk_term(
                bz.Kind.AND,
                [
                    self.tm.mk_term(bz.Kind.BV_SGE, [term, lo]),
                    self.tm.mk_term(bz.Kind.BV_SLE, [term, hi]),
                ],
            )

        raise TypeError(f"Unsupported domain value: {type(aval)}")

    def encode_op(self, op: Op, args: tuple[bz.Term, ...]) -> tuple[bz.Term, bz.Term]:
        """Encode a single op, returning (result_term, poison_free_precondition)."""
        tm = self.tm

        def b2bv1(b: bz.Term) -> bz.Term:
            return tm.mk_term(bz.Kind.ITE, [b, self.one1, self.zero1])

        def not_(b: bz.Term) -> bz.Term:
            return tm.mk_term(bz.Kind.NOT, [b])

        def and_(a: bz.Term, b: bz.Term) -> bz.Term:
            return tm.mk_term(bz.Kind.AND, [a, b])

        if op in (Op.ADD, Op.ADD_NSW, Op.ADD_NUW, Op.ADD_NSW_NUW):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_ADD, [a, b])
            conds: list[bz.Term] = []
            if op in (Op.ADD_NSW, Op.ADD_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_SADD_OVERFLOW, [a, b])))
            if op in (Op.ADD_NUW, Op.ADD_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_UADD_OVERFLOW, [a, b])))
            return res, self.mk_and(conds)

        if op in (Op.SUB, Op.SUB_NSW, Op.SUB_NUW, Op.SUB_NSW_NUW):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_SUB, [a, b])
            conds = []
            if op in (Op.SUB_NSW, Op.SUB_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_SSUB_OVERFLOW, [a, b])))
            if op in (Op.SUB_NUW, Op.SUB_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_USUB_OVERFLOW, [a, b])))
            return res, self.mk_and(conds)

        if op in (Op.MUL, Op.MUL_NSW, Op.MUL_NUW, Op.MUL_NSW_NUW):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_MUL, [a, b])
            conds = []
            if op in (Op.MUL_NSW, Op.MUL_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_SMUL_OVERFLOW, [a, b])))
            if op in (Op.MUL_NUW, Op.MUL_NSW_NUW):
                conds.append(not_(tm.mk_term(bz.Kind.BV_UMUL_OVERFLOW, [a, b])))
            return res, self.mk_and(conds)

        if op in (Op.UDIV, Op.UDIV_EXACT):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_UDIV, [a, b])
            nz = tm.mk_term(bz.Kind.DISTINCT, [b, self.zeroN])
            if op is Op.UDIV_EXACT:
                exact = tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_UREM, [a, b]), self.zeroN])
                return res, and_(nz, exact)
            return res, nz

        if op in (Op.SDIV, Op.SDIV_EXACT):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_SDIV, [a, b])
            nz = tm.mk_term(bz.Kind.DISTINCT, [b, self.zeroN])
            no_ov = not_(tm.mk_term(bz.Kind.BV_SDIV_OVERFLOW, [a, b]))
            pre = and_(nz, no_ov)
            if op is Op.SDIV_EXACT:
                exact = tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_SREM, [a, b]), self.zeroN])
                return res, and_(pre, exact)
            return res, pre

        if op is Op.UREM:
            a, b = args
            return tm.mk_term(bz.Kind.BV_UREM, [a, b]), tm.mk_term(bz.Kind.DISTINCT, [b, self.zeroN])

        if op is Op.SREM:
            a, b = args
            nz = tm.mk_term(bz.Kind.DISTINCT, [b, self.zeroN])
            no_ov = not_(tm.mk_term(bz.Kind.BV_SDIV_OVERFLOW, [a, b]))
            return tm.mk_term(bz.Kind.BV_SREM, [a, b]), and_(nz, no_ov)

        if op is Op.AND:
            return tm.mk_term(bz.Kind.BV_AND, list(args)), self.true
        if op is Op.OR:
            return tm.mk_term(bz.Kind.BV_OR, list(args)), self.true
        if op is Op.OR_DISJOINT:
            a, b = args
            disj = tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_AND, [a, b]), self.zeroN])
            return tm.mk_term(bz.Kind.BV_OR, [a, b]), disj
        if op is Op.XOR:
            return tm.mk_term(bz.Kind.BV_XOR, list(args)), self.true

        if op in (Op.SHL, Op.SHL_NSW, Op.SHL_NUW, Op.SHL_NSW_NUW):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_SHL, [a, b])
            conds = [tm.mk_term(bz.Kind.BV_ULT, [b, self.widthN])]
            if op in (Op.SHL_NUW, Op.SHL_NSW_NUW):
                conds.append(tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_SHR, [res, b]), a]))
            if op in (Op.SHL_NSW, Op.SHL_NSW_NUW):
                conds.append(tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_ASHR, [res, b]), a]))
            return res, self.mk_and(conds)

        if op in (Op.LSHR, Op.LSHR_EXACT):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_SHR, [a, b])
            in_bounds = tm.mk_term(bz.Kind.BV_ULT, [b, self.widthN])
            if op is Op.LSHR_EXACT:
                exact = tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_SHL, [res, b]), a])
                return res, and_(in_bounds, exact)
            return res, in_bounds

        if op in (Op.ASHR, Op.ASHR_EXACT):
            a, b = args
            res = tm.mk_term(bz.Kind.BV_ASHR, [a, b])
            in_bounds = tm.mk_term(bz.Kind.BV_ULT, [b, self.widthN])
            if op is Op.ASHR_EXACT:
                exact = tm.mk_term(bz.Kind.EQUAL, [tm.mk_term(bz.Kind.BV_SHL, [res, b]), a])
                return res, and_(in_bounds, exact)
            return res, in_bounds

        icmp_map = {
            Op.ICMP_EQ: bz.Kind.EQUAL,
            Op.ICMP_NE: bz.Kind.DISTINCT,
            Op.ICMP_ULT: bz.Kind.BV_ULT,
            Op.ICMP_ULE: bz.Kind.BV_ULE,
            Op.ICMP_UGT: bz.Kind.BV_UGT,
            Op.ICMP_UGE: bz.Kind.BV_UGE,
            Op.ICMP_SLT: bz.Kind.BV_SLT,
            Op.ICMP_SLE: bz.Kind.BV_SLE,
            Op.ICMP_SGT: bz.Kind.BV_SGT,
            Op.ICMP_SGE: bz.Kind.BV_SGE,
        }
        if op in icmp_map:
            return b2bv1(tm.mk_term(icmp_map[op], list(args))), self.true

        if op is Op.SELECT:
            c, t, f = args
            cond = tm.mk_term(bz.Kind.EQUAL, [c, self.one1])
            return tm.mk_term(bz.Kind.ITE, [cond, t, f]), self.true

        if op is Op.ZEXT:
            if self.width == 1:
                return args[0], self.true
            return tm.mk_term(bz.Kind.BV_ZERO_EXTEND, [args[0]], [self.width - 1]), self.true

        if op is Op.SEXT:
            if self.width == 1:
                return args[0], self.true
            return tm.mk_term(bz.Kind.BV_SIGN_EXTEND, [args[0]], [self.width - 1]), self.true

        if op is Op.TRUNC:
            return tm.mk_term(bz.Kind.BV_EXTRACT, [args[0]], [0, 0]), self.true

        if op is Op.NEG:
            return tm.mk_term(bz.Kind.BV_NEG, [args[0]]), self.true

        if op is Op.NOT:
            return tm.mk_term(bz.Kind.BV_NOT, [args[0]]), self.true

        if op is Op.ABS:
            a = args[0]
            is_neg = tm.mk_term(bz.Kind.BV_SLT, [a, self.zeroN])
            return tm.mk_term(bz.Kind.ITE, [is_neg, tm.mk_term(bz.Kind.BV_NEG, [a]), a]), self.true

        if op is Op.UMIN:
            a, b = args
            return tm.mk_term(bz.Kind.ITE, [tm.mk_term(bz.Kind.BV_ULT, [a, b]), a, b]), self.true
        if op is Op.UMAX:
            a, b = args
            return tm.mk_term(bz.Kind.ITE, [tm.mk_term(bz.Kind.BV_UGT, [a, b]), a, b]), self.true
        if op is Op.SMIN:
            a, b = args
            return tm.mk_term(bz.Kind.ITE, [tm.mk_term(bz.Kind.BV_SLT, [a, b]), a, b]), self.true
        if op is Op.SMAX:
            a, b = args
            return tm.mk_term(bz.Kind.ITE, [tm.mk_term(bz.Kind.BV_SGT, [a, b]), a, b]), self.true

        raise ValueError(f"Unsupported op in BitwuzlaEncoder: {op}")

    def encode_pattern(
        self,
        pat: Pattern,
        var_prefix: str = "x",
    ) -> tuple[dict[str, bz.Term], bz.Term, bz.Term]:
        """Encode `pat`, returning (input_terms, root_term, defined_precondition)."""
        terms: dict[str, bz.Term] = {}
        defs: dict[str, bz.Term] = {}
        in_terms: dict[str, bz.Term] = {}
        for inp in pat.inputs:
            t = self.tm.mk_const(self.sort_for(inp.ty), f"{var_prefix}_{inp.name}")
            terms[inp.name] = t
            defs[inp.name] = self.true
            in_terms[inp.name] = t

        for node in pat.nodes:
            arg_terms = tuple(terms[a] for a in node.args)
            res_term, op_def = self.encode_op(node.op, arg_terms)
            if node.op is Op.SELECT:
                c_term = arg_terms[0]
                c_def = defs[node.args[0]]
                t_def = defs[node.args[1]]
                f_def = defs[node.args[2]]
                cond = self.tm.mk_term(bz.Kind.EQUAL, [c_term, self.one1])
                arm_def = self.tm.mk_term(bz.Kind.ITE, [cond, t_def, f_def])
                node_def = self.mk_and([c_def, arm_def, op_def])
            else:
                node_def = self.mk_and([defs[a] for a in node.args] + [op_def])
            terms[node.id] = res_term
            defs[node.id] = node_def

        return in_terms, terms[pat.root], defs[pat.root]


class SMTSynthesizer:
    """Computes maximally precise abstract outputs via quantifier-free Bitwuzla queries."""

    def __init__(self, timeout_ms: int = 2000) -> None:
        self.timeout_ms = timeout_ms
        # Memoization cache for single-op best transformers (used by pat#_seq)
        self._single_op_cache: dict[tuple[Any, ...], DomainVal] = {}

    def _new_solver(self, tm: bz.TermManager) -> bz.Bitwuzla:
        opts = bz.Options()
        opts.set(bz.Option.PRODUCE_MODELS, True)
        opts.set(bz.Option.TIME_LIMIT_PER, self.timeout_ms)
        return bz.Bitwuzla(tm, opts)

    def synthesize_best(
        self,
        pat: Pattern,
        domain: DomainKind,
        width: int,
        inputs: tuple[DomainVal, ...],
    ) -> SynthResult:
        """Compute f#_best(inputs) for `pat` in `domain` at bitwidth `width`."""
        if len(inputs) != len(pat.inputs):
            raise ValueError(f"Expected {len(pat.inputs)} inputs, got {len(inputs)}")
        out_width = 1 if pat.root_type is NodeType.BOOL else width
        if any(a.is_bottom for a in inputs):
            return SynthResult(domain_bottom(domain, out_width), timed_out=False, smt_queries=0)

        tm = bz.TermManager()
        enc = BitwuzlaEncoder(tm, width)
        in_terms, out_term, defined = enc.encode_pattern(pat)

        solver = self._new_solver(tm)
        solver.assert_formula(defined)
        for inp, aval in zip(pat.inputs, inputs):
            solver.assert_formula(enc.encode_membership(in_terms[inp.name], aval))

        queries = 1
        res = solver.check_sat()
        if res == bz.Result.UNKNOWN:
            return SynthResult(domain_top(domain, out_width), timed_out=True, smt_queries=queries)
        if res == bz.Result.UNSAT:
            return SynthResult(domain_bottom(domain, out_width), timed_out=False, smt_queries=queries)

        model_val = int(solver.get_value(out_term).value(10))

        if domain is DomainKind.KNOWN_BITS:
            return self._synth_known_bits(tm, solver, out_term, out_width, model_val, queries)
        if domain is DomainKind.UCONST_RANGE:
            return self._synth_ucr(tm, enc, solver, out_term, out_width, model_val, queries)
        return self._synth_scr(tm, enc, solver, out_term, out_width, model_val, queries)

    def _synth_known_bits(
        self,
        tm: bz.TermManager,
        solver: bz.Bitwuzla,
        out_term: bz.Term,
        out_width: int,
        first_val: int,
        queries: int,
    ) -> SynthResult:
        """Model-guided quantifier-free per-bit KnownBits synthesis."""
        m = bitmask(out_width)
        # Candidate bits still potentially always-0 or always-1 based on observed models.
        cand_zero = (~first_val) & m
        cand_one = first_val & m
        known_zero = 0
        known_one = 0
        bv1 = tm.mk_bv_sort(1)
        one1 = tm.mk_bv_one(bv1)
        zero1 = tm.mk_bv_zero(bv1)
        timed_out = False

        for bit in range(out_width):
            bit_mask = 1 << bit
            if cand_zero & bit_mask:
                bit_term = tm.mk_term(bz.Kind.BV_EXTRACT, [out_term], [bit, bit])
                solver.push(1)
                solver.assert_formula(tm.mk_term(bz.Kind.EQUAL, [bit_term, one1]))
                queries += 1
                r = solver.check_sat()
                if r == bz.Result.UNSAT:
                    known_zero |= bit_mask
                elif r == bz.Result.SAT:
                    v = int(solver.get_value(out_term).value(10))
                    cand_zero &= (~v) & m
                    cand_one &= v & m
                else:
                    timed_out = True
                solver.pop(1)
            elif cand_one & bit_mask:
                bit_term = tm.mk_term(bz.Kind.BV_EXTRACT, [out_term], [bit, bit])
                solver.push(1)
                solver.assert_formula(tm.mk_term(bz.Kind.EQUAL, [bit_term, zero1]))
                queries += 1
                r = solver.check_sat()
                if r == bz.Result.UNSAT:
                    known_one |= bit_mask
                elif r == bz.Result.SAT:
                    v = int(solver.get_value(out_term).value(10))
                    cand_zero &= (~v) & m
                    cand_one &= v & m
                else:
                    timed_out = True
                solver.pop(1)

        return SynthResult(KnownBits(out_width, known_zero, known_one), timed_out=timed_out, smt_queries=queries)

    def _synth_ucr(
        self,
        tm: bz.TermManager,
        enc: BitwuzlaEncoder,
        solver: bz.Bitwuzla,
        out_term: bz.Term,
        out_width: int,
        first_val: int,
        queries: int,
    ) -> SynthResult:
        """Model-seeded binary search for exact unsigned interval [lo, hi]."""
        m = bitmask(out_width)
        timed_out = False

        # Find exact minimum in [0, first_val]
        lo_bound = 0
        hi_bound = first_val
        while lo_bound < hi_bound:
            mid = (lo_bound + hi_bound) // 2
            solver.push(1)
            solver.assert_formula(tm.mk_term(bz.Kind.BV_ULE, [out_term, enc.bv_const(mid, out_width)]))
            queries += 1
            r = solver.check_sat()
            if r == bz.Result.SAT:
                v = int(solver.get_value(out_term).value(10))
                hi_bound = min(mid, v)
            elif r == bz.Result.UNSAT:
                lo_bound = mid + 1
            else:
                timed_out = True
                solver.pop(1)
                break
            solver.pop(1)
        exact_lo = lo_bound

        # Find exact maximum in [first_val, m]
        lo_bound = max(first_val, exact_lo)
        hi_bound = m
        while lo_bound < hi_bound:
            mid = (lo_bound + hi_bound + 1) // 2
            solver.push(1)
            solver.assert_formula(tm.mk_term(bz.Kind.BV_UGE, [out_term, enc.bv_const(mid, out_width)]))
            queries += 1
            r = solver.check_sat()
            if r == bz.Result.SAT:
                v = int(solver.get_value(out_term).value(10))
                lo_bound = max(mid, v)
            elif r == bz.Result.UNSAT:
                hi_bound = mid - 1
            else:
                timed_out = True
                solver.pop(1)
                break
            solver.pop(1)
        exact_hi = hi_bound

        return SynthResult(UConstRange(out_width, exact_lo, exact_hi), timed_out=timed_out, smt_queries=queries)

    def _synth_scr(
        self,
        tm: bz.TermManager,
        enc: BitwuzlaEncoder,
        solver: bz.Bitwuzla,
        out_term: bz.Term,
        out_width: int,
        first_val_u: int,
        queries: int,
    ) -> SynthResult:
        """Model-seeded binary search for exact signed interval [lo, hi]."""
        smin = signed_min(out_width)
        smax = signed_max(out_width)
        first_s = to_signed(first_val_u, out_width)
        timed_out = False

        # Find exact signed minimum in [smin, first_s]
        lo_bound = smin
        hi_bound = first_s
        while lo_bound < hi_bound:
            mid = (lo_bound + hi_bound) // 2
            solver.push(1)
            solver.assert_formula(tm.mk_term(bz.Kind.BV_SLE, [out_term, enc.bv_const(mid, out_width)]))
            queries += 1
            r = solver.check_sat()
            if r == bz.Result.SAT:
                v = to_signed(int(solver.get_value(out_term).value(10)), out_width)
                hi_bound = min(mid, v)
            elif r == bz.Result.UNSAT:
                lo_bound = mid + 1
            else:
                timed_out = True
                solver.pop(1)
                break
            solver.pop(1)
        exact_lo = lo_bound

        # Find exact signed maximum in [first_s, smax]
        lo_bound = max(first_s, exact_lo)
        hi_bound = smax
        while lo_bound < hi_bound:
            mid = (lo_bound + hi_bound + 1) // 2
            solver.push(1)
            solver.assert_formula(tm.mk_term(bz.Kind.BV_SGE, [out_term, enc.bv_const(mid, out_width)]))
            queries += 1
            r = solver.check_sat()
            if r == bz.Result.SAT:
                v = to_signed(int(solver.get_value(out_term).value(10)), out_width)
                lo_bound = max(mid, v)
            elif r == bz.Result.UNSAT:
                hi_bound = mid - 1
            else:
                timed_out = True
                solver.pop(1)
                break
            solver.pop(1)
        exact_hi = hi_bound

        return SynthResult(SConstRange(out_width, exact_lo, exact_hi), timed_out=timed_out, smt_queries=queries)

    def single_op_best(
        self,
        op: Op,
        domain: DomainKind,
        width: int,
        arg_vals: tuple[DomainVal, ...],
    ) -> DomainVal:
        """Best abstract transformer for a single instruction (cached)."""
        key = (op, domain, width, arg_vals)
        cached = self._single_op_cache.get(key)
        if cached is not None:
            return cached
        pb = PatternBuilder()
        arg_tys = op_arg_types(op)
        in_vars = [pb.var(f"a{i}", ty) for i, ty in enumerate(arg_tys)]
        root = pb.op(op, *in_vars)
        single_pat = pb.build(root)
        res = self.synthesize_best(single_pat, domain, width, arg_vals).output
        self._single_op_cache[key] = res
        return res

    def eval_sequential_best(
        self,
        pat: Pattern,
        domain: DomainKind,
        width: int,
        inputs: tuple[DomainVal, ...],
    ) -> DomainVal:
        """Compute pat#_seq(inputs): sequential composition of best per-op transformers (Def 3.9)."""
        env: dict[str, DomainVal] = {
            inp.name: aval for inp, aval in zip(pat.inputs, inputs)
        }
        for node in pat.nodes:
            arg_vals = tuple(env[a] for a in node.args)
            env[node.id] = self.single_op_best(node.op, domain, width, arg_vals)
        return env[pat.root]

    def verify_entry_sound(
        self,
        pat: Pattern,
        width: int,
        inputs: tuple[DomainVal, ...],
        output: DomainVal,
    ) -> bool:
        """Independent SMT proof that ∀c ∈ γ(inputs). defined(c) => pat(c) ∈ γ(output)."""
        tm = bz.TermManager()
        enc = BitwuzlaEncoder(tm, width)
        in_terms, out_term, defined = enc.encode_pattern(pat)
        solver = self._new_solver(tm)
        solver.assert_formula(defined)
        for inp, aval in zip(pat.inputs, inputs):
            solver.assert_formula(enc.encode_membership(in_terms[inp.name], aval))
        # Negate postcondition: try to find counterexample outside γ(output)
        solver.assert_formula(tm.mk_term(bz.Kind.NOT, [enc.encode_membership(out_term, output)]))
        return solver.check_sat() == bz.Result.UNSAT
