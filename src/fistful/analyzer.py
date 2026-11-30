"""SimplyTheBest-powered static analyzer for safety verification & false-positive reduction.

Implements:
  - Figure 2 (Demand-driven abstract domain analysis over LLVM SSA IR)
  - Figure 3 & Definition 3.11 (Multi-pattern lookup-table deployment with effective depth)
  - Section 4.1 (Backward SSA DAG pattern slicing with SSA reuse preservation)
  - Section 4.3 (Abstract input profiling hook for reduced canonical patterns)
  - 6 static analysis safety checkers: div-by-zero, shift-ub, buffer-oob,
    alignment, integer-overflow, and assert-violation.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Any

from .base_transformers import eval_base_op
from .domains import (
    DomainKind,
    DomainVal,
    KnownBits,
    ReducedProduct,
    SConstRange,
    UConstRange,
    bitmask,
    domain_bottom,
    domain_constant,
    domain_top,
    signed_max,
    signed_min,
    to_signed,
    to_unsigned,
)
from .ir import (
    COMMUTATIVE_OPS,
    ICMP_FLIP,
    NodeType,
    Op,
    Pattern,
    PatternBuilder,
    canonicalize_pattern,
    op_result_type,
)
from .llvm_parser import ConstInt, IRBlock, IRFunction, IRInst, IRModule, IRValue, SSARef
from .tables import TableLibrary


@dataclass(frozen=True)
class SafetyFinding:
    rule_id: str  # div-by-zero | shift-ub | buffer-oob | alignment | overflow | assert-violation
    status: str   # safe | alarm | unreachable
    source_file: str
    function: str
    line_no: int
    message: str
    expression: str
    abstract_value: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "status": self.status,
            "source_file": self.source_file,
            "function": self.function,
            "line_no": self.line_no,
            "message": self.message,
            "expression": self.expression,
            "abstract_value": self.abstract_value,
        }


@dataclass
class AnalysisMetrics:
    total_queries: dict[str, int] = field(default_factory=lambda: {d.value: 0 for d in DomainKind})
    improved_queries: dict[str, int] = field(default_factory=lambda: {d.value: 0 for d in DomainKind})
    bits_added: dict[str, float] = field(default_factory=lambda: {d.value: 0.0 for d in DomainKind})
    baseline_bits: dict[str, float] = field(default_factory=lambda: {d.value: 0.0 for d in DomainKind})
    elapsed_ms: float = 0.0
    pattern_hits: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_queries": dict(self.total_queries),
            "improved_queries": dict(self.improved_queries),
            "bits_added": {k: round(v, 3) for k, v in self.bits_added.items()},
            "baseline_bits": {k: round(v, 3) for k, v in self.baseline_bits.items()},
            "elapsed_ms": round(self.elapsed_ms, 3),
            "pattern_hits": dict(self.pattern_hits),
        }


@dataclass
class AnalysisReport:
    findings: list[SafetyFinding]
    metrics: AnalysisMetrics

    @property
    def alarms(self) -> list[SafetyFinding]:
        return [f for f in self.findings if f.status == "alarm"]

    @property
    def safe_checks(self) -> list[SafetyFinding]:
        return [f for f in self.findings if f.status == "safe"]

    @property
    def total_checks(self) -> int:
        return len(self.findings)

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_checks": self.total_checks,
            "safe": len(self.safe_checks),
            "alarms": len(self.alarms),
            "metrics": self.metrics.to_dict(),
            "findings": [f.to_dict() for f in self.findings],
        }


class PatternMiner:
    """Pass 1 hook (Section 4.1): records backward SSA DAGs seen during analysis queries."""

    def __init__(self) -> None:
        # domain -> width -> canonical_key -> (Pattern, total_count)
        self.patterns: dict[DomainKind, dict[int, dict[str, tuple[Pattern, int]]]] = {
            dk: {} for dk in DomainKind
        }
        # Track patterns mined specifically at unresolved safety alarms
        self.alarm_patterns: dict[DomainKind, dict[int, set[str]]] = {
            dk: {} for dk in DomainKind
        }

    def record(self, domain: DomainKind, width: int, pat: Pattern, at_alarm: bool = False) -> None:
        if pat.num_instructions == 0:
            return
        canon = canonicalize_pattern(pat)
        key = canon.format_expr()
        wmap = self.patterns[domain].setdefault(width, {})
        if key in wmap:
            prev_pat, cnt = wmap[key]
            wmap[key] = (prev_pat, cnt + 1)
        else:
            wmap[key] = (canon, 1)
        if at_alarm:
            self.alarm_patterns[domain].setdefault(width, set()).add(key)


class InputProfiler:
    """Pass 2 hook (Section 4.3): deploys stub transformers to collect observed S_pat."""

    def __init__(self, patterns: dict[tuple[DomainKind, int], list[Pattern]]) -> None:
        # Index candidate patterns by (domain, width, root_op)
        self._by_root: dict[tuple[DomainKind, int, Op], list[Pattern]] = {}
        # Observed abstract inputs: (domain, width, canon_key) -> {input_tuple: freq}
        self.observed: dict[tuple[DomainKind, int, str], dict[tuple[DomainVal, ...], int]] = {}
        self.pattern_by_key: dict[tuple[DomainKind, int, str], Pattern] = {}

        for (dk, width), pats in patterns.items():
            for pat in pats:
                rn = pat.root_node
                if rn is None:
                    continue
                self._by_root.setdefault((dk, width, rn.op), []).append(pat)
                k = (dk, width, pat.format_expr())
                self.pattern_by_key[k] = pat
                self.observed.setdefault(k, {})

    def candidates(self, domain: DomainKind, width: int, root_op: Op) -> list[Pattern]:
        return self._by_root.get((domain, width, root_op), [])

    def record_input(
        self,
        domain: DomainKind,
        width: int,
        pat: Pattern,
        inputs: tuple[DomainVal, ...],
    ) -> None:
        k = (domain, width, pat.format_expr())
        bucket = self.observed.setdefault(k, {})
        bucket[inputs] = bucket.get(inputs, 0) + 1


def _inst_pattern_width(inst: IRInst) -> int:
    """The uniform integer bitwidth N for a pattern node (i1 ops use cmp_width or operand width)."""
    if inst.op is None:
        return 0
    if inst.op in (Op.ZEXT, Op.SEXT):
        return inst.width
    if inst.op is Op.TRUNC:
        return inst.args[0].width if inst.args else 0
    if inst.width == 1 and "cmp_width" in inst.extra:
        return int(inst.extra["cmp_width"])
    return inst.width


def slice_ssa_dag(
    root_inst: IRInst,
    def_map: dict[str, IRInst],
    budget: int,
    target_width: int,
) -> Pattern | None:
    """Slice backward SSA DAG rooted at `root_inst` within `budget` (Section 4.1).

    Preserves SSA value sharing (assigning one node/input per LLVM SSA value)
    and stops at constants, unsupported ops, width changes, or depth budget.
    """
    if root_inst.kind != "op" or root_inst.op is None or target_width <= 0:
        return None

    pb = PatternBuilder()
    ssa_to_ref: dict[str, str] = {}
    const_counter = 0

    def is_compatible(inst: IRInst) -> bool:
        if inst.kind != "op" or inst.op is None:
            return False
        pw = _inst_pattern_width(inst)
        if pw != target_width:
            return False
        # Verify operand types match {i1, iN}
        for a in inst.args:
            if a.width not in (1, target_width):
                return False
        return True

    def expand_val(val: IRValue, rem: int, visiting: set[str]) -> str:
        nonlocal const_counter
        ty = NodeType.BOOL if val.width == 1 else NodeType.INT
        if isinstance(val, ConstInt):
            # Constants become pattern leaf inputs (abstracted as singleton constants during profiling!)
            cname = f"c{const_counter}"
            const_counter += 1
            return pb.var(cname, ty)

        if val.name in ssa_to_ref:
            return ssa_to_ref[val.name]

        inst = def_map.get(val.name)
        if rem <= 0 or inst is None or val.name in visiting or not is_compatible(inst):
            ref = pb.var(val.name, ty)
            ssa_to_ref[val.name] = ref
            return ref

        visiting.add(val.name)
        arg_refs = tuple(expand_val(a, rem - 1, visiting) for a in inst.args)
        visiting.remove(val.name)
        assert inst.op is not None
        ref = pb.op(inst.op, *arg_refs)
        ssa_to_ref[val.name] = ref
        return ref

    if not is_compatible(root_inst):
        return None

    root_visiting = {root_inst.result} if root_inst.result else set()
    root_args = tuple(expand_val(a, max(0, budget - 1), root_visiting) for a in root_inst.args)
    root_ref = pb.op(root_inst.op, *root_args)
    return pb.build(root_ref)


def match_ir_pattern(
    pat: Pattern,
    root_inst: IRInst,
    def_map: dict[str, IRInst],
    target_width: int,
) -> dict[str, IRValue] | None:
    """Match a Pattern directly against an LLVM IR instruction rooted at `root_inst`.

    Returns substitution mapping each pattern input name -> concrete IRValue (SSARef or ConstInt),
    enforcing SSA identity whenever a pattern variable appears multiple times!
    """
    p_nmap = pat.node_map
    p_imap = pat.input_map

    def val_matches_type(val: IRValue, ty: NodeType) -> bool:
        return val.width == (1 if ty is NodeType.BOOL else target_width)

    def unify_inst(p_node_id: str, inst: IRInst, subst: dict[str, IRValue]) -> list[dict[str, IRValue]]:
        if inst.kind != "op" or inst.op is None:
            return []
        if _inst_pattern_width(inst) != target_width:
            return []
        pn = p_nmap[p_node_id]

        alignments: list[tuple[IRValue, ...]] = []
        if pn.op == inst.op:
            alignments.append(inst.args)
            if pn.op in COMMUTATIVE_OPS and len(inst.args) == 2 and inst.args[0] != inst.args[1]:
                alignments.append((inst.args[1], inst.args[0]))
        elif ICMP_FLIP.get(inst.op) == pn.op or ICMP_FLIP.get(pn.op) == inst.op:
            alignments.append((inst.args[1], inst.args[0]))

        out: list[dict[str, IRValue]] = []
        for ir_args in alignments:
            states = [subst]
            for pa, ia in zip(pn.args, ir_args):
                next_states: list[dict[str, IRValue]] = []
                for st in states:
                    next_states.extend(unify_ref(pa, ia, st))
                states = next_states
                if not states:
                    break
            out.extend(states)
        return out

    def unify_ref(p_ref: str, ir_val: IRValue, subst: dict[str, IRValue]) -> list[dict[str, IRValue]]:
        if p_ref in p_imap:
            if not val_matches_type(ir_val, p_imap[p_ref].ty):
                return []
            if p_ref in subst:
                return [subst] if subst[p_ref] == ir_val else []
            nxt = dict(subst)
            nxt[p_ref] = ir_val
            return [nxt]
        if not isinstance(ir_val, SSARef):
            return []
        sub_inst = def_map.get(ir_val.name)
        if sub_inst is None:
            return []
        return unify_inst(p_ref, sub_inst, subst)

    if pat.root not in p_nmap:
        return None
    results = unify_inst(pat.root, root_inst, {})
    return results[0] if results else None


def _cast_domain_width(
    val: DomainVal,
    cast_op: str,
    src_w: int,
    dst_w: int,
) -> DomainVal:
    """Sound width-changing cast (zext/sext/trunc) for KnownBits, UConstRange, SConstRange."""
    if val.is_bottom:
        if isinstance(val, KnownBits):
            return KnownBits.bottom(dst_w)
        if isinstance(val, UConstRange):
            return UConstRange.bottom(dst_w)
        return SConstRange.bottom(dst_w)

    dst_m = bitmask(dst_w)

    if isinstance(val, KnownBits):
        if cast_op == "trunc":
            return KnownBits(dst_w, val.zeros & dst_m, val.ones & dst_m)
        if cast_op == "zext":
            hi_zeros = dst_m ^ bitmask(src_w)
            return KnownBits(dst_w, val.zeros | hi_zeros, val.ones)
        if cast_op == "sext":
            hi_mask = dst_m ^ bitmask(src_w)
            if val.is_non_negative:
                return KnownBits(dst_w, val.zeros | hi_mask, val.ones)
            if val.is_negative:
                return KnownBits(dst_w, val.zeros, val.ones | hi_mask)
            return KnownBits(dst_w, val.zeros, val.ones)

    if isinstance(val, UConstRange):
        if cast_op == "zext":
            return UConstRange(dst_w, val.lo, val.hi)
        if cast_op == "trunc":
            if val.hi <= dst_m:
                return UConstRange(dst_w, val.lo, val.hi)
            return UConstRange.top(dst_w)
        if cast_op == "sext":
            sign_src = 1 << (src_w - 1)
            if val.hi < sign_src:
                return UConstRange(dst_w, val.lo, val.hi)
            if val.lo >= sign_src:
                s_lo = to_signed(val.lo, src_w)
                s_hi = to_signed(val.hi, src_w)
                return UConstRange(dst_w, to_unsigned(s_lo, dst_w), to_unsigned(s_hi, dst_w))
            return UConstRange.top(dst_w)

    if isinstance(val, SConstRange):
        if cast_op == "sext":
            return SConstRange(dst_w, val.lo, val.hi)
        if cast_op == "zext":
            if val.lo >= 0:
                return SConstRange(dst_w, val.lo, val.hi)
            if val.hi < 0:
                return SConstRange(dst_w, to_unsigned(val.lo, src_w), to_unsigned(val.hi, src_w))
            return SConstRange(dst_w, 0, bitmask(src_w))
        if cast_op == "trunc":
            if signed_min(dst_w) <= val.lo and val.hi <= signed_max(dst_w):
                return SConstRange(dst_w, val.lo, val.hi)
            return SConstRange.top(dst_w)

    return domain_top(
        DomainKind.KNOWN_BITS if isinstance(val, KnownBits) else (
            DomainKind.UCONST_RANGE if isinstance(val, UConstRange) else DomainKind.SCONST_RANGE
        ),
        dst_w,
    )


def _refine_branch_predicate(
    cond_inst: IRInst,
    take_true: bool,
) -> tuple[str, ReducedProduct] | None:
    """Extract sound single-variable refinement from `icmp pred %x, const` on branch edge."""
    if cond_inst.kind != "op" or cond_inst.op is None:
        return None
    op = cond_inst.op
    if len(cond_inst.args) != 2:
        return None
    lhs, rhs = cond_inst.args
    w = int(cond_inst.extra.get("cmp_width", lhs.width))
    if w <= 0:
        return None

    # Normalize so SSA var is on LHS and ConstInt is on RHS
    if isinstance(lhs, ConstInt) and isinstance(rhs, SSARef):
        flip_map = {
            Op.ICMP_EQ: Op.ICMP_EQ,
            Op.ICMP_NE: Op.ICMP_NE,
            Op.ICMP_ULT: Op.ICMP_UGT,
            Op.ICMP_ULE: Op.ICMP_UGE,
            Op.ICMP_UGT: Op.ICMP_ULT,
            Op.ICMP_UGE: Op.ICMP_ULE,
            Op.ICMP_SLT: Op.ICMP_SGT,
            Op.ICMP_SLE: Op.ICMP_SGE,
            Op.ICMP_SGT: Op.ICMP_SLT,
            Op.ICMP_SGE: Op.ICMP_SLE,
        }
        if op not in flip_map:
            return None
        op = flip_map[op]
        lhs, rhs = rhs, lhs

    if not (isinstance(lhs, SSARef) and isinstance(rhs, ConstInt)):
        return None

    if not take_true:
        neg_map = {
            Op.ICMP_EQ: Op.ICMP_NE,
            Op.ICMP_NE: Op.ICMP_EQ,
            Op.ICMP_ULT: Op.ICMP_UGE,
            Op.ICMP_ULE: Op.ICMP_UGT,
            Op.ICMP_UGT: Op.ICMP_ULE,
            Op.ICMP_UGE: Op.ICMP_ULT,
            Op.ICMP_SLT: Op.ICMP_SGE,
            Op.ICMP_SLE: Op.ICMP_SGT,
            Op.ICMP_SGT: Op.ICMP_SLE,
            Op.ICMP_SGE: Op.ICMP_SLT,
        }
        if op not in neg_map:
            return None
        op = neg_map[op]

    c_u = to_unsigned(rhs.value, w)
    c_s = to_signed(rhs.value, w)
    m = bitmask(w)
    smin = signed_min(w)
    smax = signed_max(w)

    kb = KnownBits.top(w)
    ucr = UConstRange.top(w)
    scr = SConstRange.top(w)

    if op is Op.ICMP_EQ:
        return lhs.name, ReducedProduct.constant(w, c_u)
    if op is Op.ICMP_NE:
        if c_u == 0:
            ucr = UConstRange(w, 1, m)
        elif c_u == m:
            ucr = UConstRange(w, 0, m - 1)
        return lhs.name, ReducedProduct(kb, ucr, scr).reduce()
    if op is Op.ICMP_ULT:
        ucr = UConstRange.bottom(w) if c_u == 0 else UConstRange(w, 0, c_u - 1)
    elif op is Op.ICMP_ULE:
        ucr = UConstRange(w, 0, c_u)
    elif op is Op.ICMP_UGT:
        ucr = UConstRange.bottom(w) if c_u == m else UConstRange(w, c_u + 1, m)
    elif op is Op.ICMP_UGE:
        ucr = UConstRange(w, c_u, m)
    elif op is Op.ICMP_SLT:
        scr = SConstRange.bottom(w) if c_s == smin else SConstRange(w, smin, c_s - 1)
    elif op is Op.ICMP_SLE:
        scr = SConstRange(w, smin, c_s)
    elif op is Op.ICMP_SGT:
        scr = SConstRange.bottom(w) if c_s == smax else SConstRange(w, c_s + 1, smax)
    elif op is Op.ICMP_SGE:
        scr = SConstRange(w, c_s, smax)
    else:
        return None

    return lhs.name, ReducedProduct(kb, ucr, scr).reduce()


class StaticAnalyzer:
    """Demand-driven static analyzer supporting mining, profiling, and table deployment."""

    def __init__(
        self,
        library: TableLibrary | None = None,
        miner: PatternMiner | None = None,
        profiler: InputProfiler | None = None,
        max_depth: int = 6,
        use_reduced_product: bool = True,
    ) -> None:
        self.library = library
        self.miner = miner
        self.profiler = profiler
        self.max_depth = max_depth
        self.use_reduced_product = use_reduced_product

    def _compute_block_facts(self, fn: IRFunction) -> dict[str, dict[str, ReducedProduct]]:
        """Forward path-sensitive branch-condition refinement across CFG blocks."""
        def_map = fn.def_map()
        in_facts: dict[str, dict[str, ReducedProduct]] = {}
        if not fn.blocks:
            return in_facts

        bb_map = {bb.label: bb for bb in fn.blocks}
        in_facts[fn.blocks[0].label] = {}

        # Propagate edge refinements in block order (2 passes handles simple loops safely)
        for _ in range(2):
            for bb in fn.blocks:
                cur = in_facts.get(bb.label, {})
                if not bb.insts:
                    continue
                term = bb.insts[-1]
                if term.kind != "br":
                    continue

                edges: list[tuple[str, dict[str, ReducedProduct]]] = []
                if term.extra.get("conditional"):
                    cond_val = term.args[0]
                    cond_inst = def_map.get(cond_val.name) if isinstance(cond_val, SSARef) else None
                    for take_true, tgt in (
                        (True, term.extra["true_bb"]),
                        (False, term.extra["false_bb"]),
                    ):
                        edge_env = dict(cur)
                        if cond_inst is not None:
                            ref = _refine_branch_predicate(cond_inst, take_true)
                            if ref is not None:
                                var_name, prod = ref
                                if var_name in edge_env:
                                    edge_env[var_name] = edge_env[var_name].meet(prod)
                                else:
                                    edge_env[var_name] = prod
                        edges.append((tgt, edge_env))
                else:
                    edges.append((term.extra["target_bb"], dict(cur)))

                for tgt, edge_env in edges:
                    if tgt not in bb_map:
                        continue
                    if tgt not in in_facts:
                        in_facts[tgt] = dict(edge_env)
                    else:
                        # Sound join at control-flow merge
                        merged: dict[str, ReducedProduct] = {}
                        prev = in_facts[tgt]
                        for k in set(prev.keys()) & set(edge_env.keys()):
                            merged[k] = prev[k].join(edge_env[k])
                        in_facts[tgt] = merged

        return in_facts

    def _compute_domain(
        self,
        val: IRValue,
        domain: DomainKind,
        depth: int,
        def_map: dict[str, IRInst],
        block_facts: dict[str, ReducedProduct],
        metrics: AnalysisMetrics,
        cache: dict[tuple[str, DomainKind, int], DomainVal],
        at_alarm: bool = False,
    ) -> DomainVal:
        """Figure 2 & Figure 3: demand-driven abstract value query with instrumentation hooks."""
        w = val.width
        if w <= 0:
            return domain_top(domain, 64)
        if isinstance(val, ConstInt):
            return domain_constant(domain, w, val.value)

        ckey = (val.name, domain, depth)
        if ckey in cache and self.miner is None and self.profiler is None:
            return cache[ckey]

        result = domain_top(domain, w)
        if val.name in block_facts and block_facts[val.name].width == w:
            result = result.meet(block_facts[val.name].get(domain))

        if depth > self.max_depth:
            return result

        inst = def_map.get(val.name)
        if inst is None:
            return result

        if inst.kind == "cast_width" and inst.args:
            src_v = inst.args[0]
            src_res = self._compute_domain(
                src_v, domain, depth + 1, def_map, block_facts, metrics, cache, at_alarm=at_alarm
            )
            casted = _cast_domain_width(
                src_res,
                inst.extra["cast_op"],
                int(inst.extra["src_width"]),
                int(inst.extra["dst_width"]),
            )
            result = result.meet(casted)
            cache[ckey] = result
            return result

        if inst.kind == "phi" and inst.args:
            acc = domain_bottom(domain, w)
            for inc_v in inst.args:
                inc_res = self._compute_domain(
                    inc_v, domain, depth + 1, def_map, block_facts, metrics, cache, at_alarm=at_alarm
                )
                acc = acc.join(inc_res)
            result = result.meet(acc)
            cache[ckey] = result
            return result

        if inst.kind != "op" or inst.op is None:
            return result

        metrics.total_queries[domain.value] += 1
        op_width = _inst_pattern_width(inst)

        # 1. Built-in per-instruction transformer (Figure 2)
        op_args = tuple(
            self._compute_domain(
                a, domain, depth + 1, def_map, block_facts, metrics, cache, at_alarm=at_alarm
            )
            for a in inst.args
        )
        base_out = eval_base_op(inst.op, domain, op_width, op_args)
        base_result = result.meet(base_out)
        metrics.baseline_bits[domain.value] += base_result.precision_bits()

        # 2. Pass 1 hook: Pattern Mining (Section 4.1)
        if self.miner is not None and op_width > 0:
            budget = max(1, self.max_depth - depth)
            sliced = slice_ssa_dag(inst, def_map, budget=budget, target_width=op_width)
            if sliced is not None:
                self.miner.record(domain, op_width, sliced, at_alarm=at_alarm)

        # 3. Pass 2 hook: Abstract Input Profiling (Section 4.3)
        if self.profiler is not None and op_width > 0:
            for pat in self.profiler.candidates(domain, op_width, inst.op):
                subst = match_ir_pattern(pat, inst, def_map, op_width)
                if subst is None:
                    continue
                eff_depths = pat.operand_effective_depths()
                obs_inputs = tuple(
                    self._compute_domain(
                        subst[inp.name],
                        domain,
                        depth + max(1, eff_depths.get(inp.name, 1)),
                        def_map,
                        block_facts,
                        metrics,
                        cache,
                        at_alarm=at_alarm,
                    )
                    for inp in pat.inputs
                )
                self.profiler.record_input(domain, op_width, pat, obs_inputs)

        # 4. Pass 3 hook: Lookup-Table Transformer Deployment (Figure 3 & Def 3.11)
        final_result = base_result
        if self.library is not None and op_width > 0:
            for tbl in self.library.candidates(domain, op_width, inst.op):
                subst = match_ir_pattern(tbl.pattern, inst, def_map, op_width)
                if subst is None:
                    continue
                eff_depths = tbl.pattern.operand_effective_depths()
                leaf_vals = tuple(
                    self._compute_domain(
                        subst[inp.name],
                        domain,
                        depth + max(1, eff_depths.get(inp.name, 1)),
                        def_map,
                        block_facts,
                        metrics,
                        cache,
                        at_alarm=at_alarm,
                    )
                    for inp in tbl.pattern.inputs
                )
                tbl_out = tbl.lookup(leaf_vals)
                if not tbl_out.is_top:
                    merged = final_result.meet(tbl_out)
                    if merged != final_result:
                        k = f"{domain.value}:{tbl.key}"
                        metrics.pattern_hits[k] = metrics.pattern_hits.get(k, 0) + 1
                    final_result = merged

        if final_result != base_result and final_result.leq(base_result):
            metrics.improved_queries[domain.value] += 1
            gain = max(0.0, final_result.precision_bits() - base_result.precision_bits())
            metrics.bits_added[domain.value] += gain

        cache[ckey] = final_result
        return final_result

    def query_product(
        self,
        val: IRValue,
        def_map: dict[str, IRInst],
        block_facts: dict[str, ReducedProduct],
        metrics: AnalysisMetrics,
        cache: dict[tuple[str, DomainKind, int], DomainVal],
        at_alarm: bool = False,
    ) -> ReducedProduct:
        kb = self._compute_domain(val, DomainKind.KNOWN_BITS, 0, def_map, block_facts, metrics, cache, at_alarm=at_alarm)
        ucr = self._compute_domain(val, DomainKind.UCONST_RANGE, 0, def_map, block_facts, metrics, cache, at_alarm=at_alarm)
        scr = self._compute_domain(val, DomainKind.SCONST_RANGE, 0, def_map, block_facts, metrics, cache, at_alarm=at_alarm)
        prod = ReducedProduct(kb, ucr, scr)  # type: ignore[arg-type]
        return prod.reduce() if self.use_reduced_product else prod

    def analyze_function(self, fn: IRFunction, metrics: AnalysisMetrics) -> list[SafetyFinding]:
        findings: list[SafetyFinding] = []
        def_map = fn.def_map()
        block_facts_map = self._compute_block_facts(fn)

        # Record static array sizes from allocas
        array_sizes: dict[str, int] = {}
        for bb in fn.blocks:
            for inst in bb.insts:
                if inst.kind == "alloca" and inst.extra.get("is_array") and inst.result:
                    array_sizes[inst.result] = int(inst.extra["array_len"])

        for bb in fn.blocks:
            bfacts = block_facts_map.get(bb.label, {})
            cache: dict[tuple[str, DomainKind, int], DomainVal] = {}

            # Check if block is statically unreachable via branch contradiction
            bb_unreachable = any(p.is_bottom for p in bfacts.values())

            for inst in bb.insts:
                # 1. Division / Remainder by zero
                if inst.kind == "op" and inst.op in (
                    Op.UDIV, Op.UDIV_EXACT, Op.SDIV, Op.SDIV_EXACT, Op.UREM, Op.SREM
                ):
                    divisor = inst.args[1]
                    prod = self.query_product(divisor, def_map, bfacts, metrics, cache)
                    if bb_unreachable or prod.is_bottom:
                        status = "unreachable"
                    elif prod.is_non_zero:
                        status = "safe"
                    else:
                        status = "alarm"
                        if self.miner is not None:
                            self.query_product(divisor, def_map, bfacts, metrics, {}, at_alarm=True)
                    findings.append(
                        SafetyFinding(
                            rule_id="div-by-zero",
                            status=status,
                            source_file=fn.source_file,
                            function=fn.name,
                            line_no=inst.line_no,
                            message=(
                                f"Divisor {divisor} proven non-zero"
                                if status == "safe"
                                else f"Potential division/remainder by zero: divisor {divisor} may be 0"
                            ),
                            expression=inst.raw,
                            abstract_value=f"KB={prod.kb} UCR={prod.ucr} SCR={prod.scr}",
                        )
                    )

                # 2. Oversized Shift UB
                elif inst.kind == "op" and inst.op in (
                    Op.SHL, Op.SHL_NSW, Op.SHL_NUW, Op.SHL_NSW_NUW,
                    Op.LSHR, Op.LSHR_EXACT, Op.ASHR, Op.ASHR_EXACT,
                ):
                    shamt = inst.args[1]
                    prod = self.query_product(shamt, def_map, bfacts, metrics, cache)
                    if bb_unreachable or prod.is_bottom:
                        status = "unreachable"
                    elif prod.ucr.hi < inst.width:
                        status = "safe"
                    else:
                        status = "alarm"
                        if self.miner is not None:
                            self.query_product(shamt, def_map, bfacts, metrics, {}, at_alarm=True)
                    findings.append(
                        SafetyFinding(
                            rule_id="shift-ub",
                            status=status,
                            source_file=fn.source_file,
                            function=fn.name,
                            line_no=inst.line_no,
                            message=(
                                f"Shift amount {shamt} proven in [0, {inst.width - 1}]"
                                if status == "safe"
                                else f"Potential oversized shift UB: {shamt} may be >= {inst.width}"
                            ),
                            expression=inst.raw,
                            abstract_value=f"KB={prod.kb} UCR={prod.ucr}",
                        )
                    )

                # 3. Buffer / Array Out-Of-Bounds (GEP on fixed-size buffer)
                elif inst.kind == "gep" and len(inst.args) >= 2:
                    base, idx_val = inst.args[0], inst.args[1]
                    arr_len = inst.extra.get("array_len")
                    if arr_len is None and isinstance(base, SSARef):
                        arr_len = array_sizes.get(base.name)
                    if arr_len is not None and idx_val.width > 0:
                        prod = self.query_product(idx_val, def_map, bfacts, metrics, cache)
                        if bb_unreachable or prod.is_bottom:
                            status = "unreachable"
                        elif prod.ucr.hi < arr_len:
                            status = "safe"
                        else:
                            status = "alarm"
                            if self.miner is not None:
                                self.query_product(idx_val, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="buffer-oob",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Buffer index {idx_val} proven in [0, {arr_len - 1}]"
                                    if status == "safe"
                                    else f"Potential buffer out-of-bounds: index {idx_val} may exceed [0, {arr_len - 1}]"
                                ),
                                expression=inst.raw,
                                abstract_value=f"KB={prod.kb} UCR={prod.ucr} SCR={prod.scr}",
                            )
                        )

                # 4-6. Explicit safety check intrinsics / assertions
                elif inst.kind == "call":
                    callee = inst.extra.get("callee", "")

                    if callee == "fistful_assert" and len(inst.args) >= 1:
                        cond = inst.args[0]
                        prod = self.query_product(cond, def_map, bfacts, metrics, cache)
                        if bb_unreachable or prod.is_bottom:
                            status = "unreachable"
                        elif prod.is_non_zero:
                            status = "safe"
                        else:
                            status = "alarm"
                            if self.miner is not None:
                                self.query_product(cond, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="assert-violation",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Assertion {cond} statically proven true"
                                    if status == "safe"
                                    else f"Unproven assertion: {cond} may evaluate to 0"
                                ),
                                expression=inst.raw,
                                abstract_value=f"KB={prod.kb} UCR={prod.ucr}",
                            )
                        )

                    elif callee == "fistful_check_aligned" and len(inst.args) >= 2:
                        addr, align_v = inst.args[0], inst.args[1]
                        align_c = align_v.value if isinstance(align_v, ConstInt) else 0
                        prod = self.query_product(addr, def_map, bfacts, metrics, cache)
                        if bb_unreachable or prod.is_bottom:
                            status = "unreachable"
                        elif align_c > 0 and (align_c & (align_c - 1)) == 0 and prod.is_aligned_to(align_c):
                            status = "safe"
                        else:
                            status = "alarm"
                            if self.miner is not None:
                                self.query_product(addr, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="alignment",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Address/offset {addr} proven {align_c}-byte aligned"
                                    if status == "safe"
                                    else f"Potential misalignment: {addr} not proven {align_c}-byte aligned"
                                ),
                                expression=inst.raw,
                                abstract_value=f"KB={prod.kb} (tz={prod.kb.count_trailing_zeros()})",
                            )
                        )

                    elif callee == "fistful_check_bounds" and len(inst.args) >= 2:
                        idx_v, lim_v = inst.args[0], inst.args[1]
                        lim_c = lim_v.value if isinstance(lim_v, ConstInt) else -1
                        prod = self.query_product(idx_v, def_map, bfacts, metrics, cache)
                        if bb_unreachable or prod.is_bottom:
                            status = "unreachable"
                        elif lim_c > 0 and prod.ucr.hi < lim_c:
                            status = "safe"
                        else:
                            status = "alarm"
                            if self.miner is not None:
                                self.query_product(idx_v, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="buffer-oob",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Index {idx_v} proven within [0, {lim_c - 1}]"
                                    if status == "safe"
                                    else f"Potential out-of-bounds: {idx_v} not proven < {lim_c}"
                                ),
                                expression=inst.raw,
                                abstract_value=f"KB={prod.kb} UCR={prod.ucr} SCR={prod.scr}",
                            )
                        )

                    elif callee == "fistful_check_nonneg" and len(inst.args) >= 1:
                        val_v = inst.args[0]
                        prod = self.query_product(val_v, def_map, bfacts, metrics, cache)
                        if bb_unreachable or prod.is_bottom:
                            status = "unreachable"
                        elif prod.scr.lo >= 0 or prod.kb.is_non_negative:
                            status = "safe"
                        else:
                            status = "alarm"
                            if self.miner is not None:
                                self.query_product(val_v, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="signed-nonneg",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Value {val_v} proven non-negative"
                                    if status == "safe"
                                    else f"Value {val_v} may be negative"
                                ),
                                expression=inst.raw,
                                abstract_value=f"KB={prod.kb} SCR={prod.scr}",
                            )
                        )

                    elif callee in (
                        "fistful_check_no_uoverflow_add",
                        "fistful_check_no_soverflow_add",
                    ) and len(inst.args) >= 2:
                        a_v, b_v = inst.args[0], inst.args[1]
                        pa = self.query_product(a_v, def_map, bfacts, metrics, cache)
                        pb = self.query_product(b_v, def_map, bfacts, metrics, cache)
                        w = a_v.width
                        if bb_unreachable or pa.is_bottom or pb.is_bottom:
                            status = "unreachable"
                        elif callee == "fistful_check_no_uoverflow_add":
                            status = "safe" if (pa.ucr.hi + pb.ucr.hi <= bitmask(w)) else "alarm"
                        else:
                            lo = pa.scr.lo + pb.scr.lo
                            hi = pa.scr.hi + pb.scr.hi
                            status = "safe" if (signed_min(w) <= lo and hi <= signed_max(w)) else "alarm"
                        if status == "alarm" and self.miner is not None:
                            self.query_product(a_v, def_map, bfacts, metrics, {}, at_alarm=True)
                            self.query_product(b_v, def_map, bfacts, metrics, {}, at_alarm=True)
                        findings.append(
                            SafetyFinding(
                                rule_id="integer-overflow",
                                status=status,
                                source_file=fn.source_file,
                                function=fn.name,
                                line_no=inst.line_no,
                                message=(
                                    f"Addition {a_v} + {b_v} proven overflow-free"
                                    if status == "safe"
                                    else f"Potential integer overflow in {a_v} + {b_v}"
                                ),
                                expression=inst.raw,
                                abstract_value=f"a=({pa.ucr},{pa.scr}) b=({pb.ucr},{pb.scr})",
                            )
                        )

        return findings

    def analyze_modules(self, modules: list[IRModule]) -> AnalysisReport:
        t0 = time.perf_counter()
        metrics = AnalysisMetrics()
        findings: list[SafetyFinding] = []
        for mod in modules:
            for fn in mod.functions:
                findings.extend(self.analyze_function(fn, metrics))
        metrics.elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return AnalysisReport(findings=findings, metrics=metrics)
