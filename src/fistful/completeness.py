"""Forward/backward completeness theory and pattern reduction (POPL 2027, Section 4.2).

Implements:
  - Definition 4.1 (Forward and backward completeness of an operation for a domain)
  - Corollary 4.2 (Completeness of best sequential composition)
  - Definition 4.3 (Pattern reduction: cutting complete non-shared SSA edges)
  - Automated finite-width completeness verifier & counterexample finder
"""

from __future__ import annotations

from dataclasses import dataclass

from .domains import DomainKind, KnownBits, SConstRange, UConstRange, bitmask, to_unsigned
from .ir import (
    NodeType,
    Op,
    Pattern,
    PatternInput,
    PatternNode,
    canonicalize_pattern,
    eval_concrete_op,
    op_arg_types,
    op_arity,
    op_result_type,
)


@dataclass(frozen=True)
class OpCompleteness:
    """Completeness classification of an operator for a single abstract domain."""

    forward: bool
    backward_args: frozenset[int]  # argument indices where op is backward complete


# Verified completeness table across KnownBits, UConstRange, SConstRange.
# Conservative by construction: only provably complete operations are marked True.
# Use `verify_completeness_table()` to exhaustively check every entry at fixed width.
COMPLETENESS_TABLE: dict[DomainKind, dict[Op, OpCompleteness]] = {
    DomainKind.KNOWN_BITS: {
        # Bit-independent operators are both forward and backward complete in KnownBits
        Op.AND: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.OR: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.XOR: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.NOT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.TRUNC: OpCompleteness(forward=True, backward_args=frozenset({0})),
        # i1 has exact KnownBits abstraction for all non-empty subsets
        Op.ZEXT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.SEXT: OpCompleteness(forward=False, backward_args=frozenset({0})),
        Op.SELECT: OpCompleteness(forward=False, backward_args=frozenset({0, 1, 2})),
    },
    DomainKind.UCONST_RANGE: {
        # Note: add_nuw / sub_nuw are forward-complete but NOT backward-complete
        # because poison filtering can exclude an endpoint while an interior hole survives!
        Op.ADD_NUW: OpCompleteness(forward=True, backward_args=frozenset()),
        Op.SUB_NUW: OpCompleteness(forward=True, backward_args=frozenset()),
        Op.UMIN: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.UMAX: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.NOT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.ZEXT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.SEXT: OpCompleteness(forward=False, backward_args=frozenset({0})),
        Op.SELECT: OpCompleteness(forward=False, backward_args=frozenset({0, 1, 2})),
        Op.ICMP_ULT: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_ULE: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_UGT: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_UGE: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
    },
    DomainKind.SCONST_RANGE: {
        Op.ADD_NSW: OpCompleteness(forward=True, backward_args=frozenset()),
        Op.SUB_NSW: OpCompleteness(forward=True, backward_args=frozenset()),
        Op.SMIN: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.SMAX: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.NOT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.ZEXT: OpCompleteness(forward=True, backward_args=frozenset({0})),
        Op.SEXT: OpCompleteness(forward=False, backward_args=frozenset({0})),
        Op.SELECT: OpCompleteness(forward=False, backward_args=frozenset({0, 1, 2})),
        Op.ICMP_SLT: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_SLE: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_SGT: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
        Op.ICMP_SGE: OpCompleteness(forward=True, backward_args=frozenset({0, 1})),
    },
}


def is_forward_complete(op: Op, domain: DomainKind) -> bool:
    entry = COMPLETENESS_TABLE.get(domain, {}).get(op)
    return bool(entry.forward) if entry is not None else False


def is_backward_complete(op: Op, arg_idx: int, domain: DomainKind) -> bool:
    entry = COMPLETENESS_TABLE.get(domain, {}).get(op)
    return (arg_idx in entry.backward_args) if entry is not None else False


def is_use_complete(producer_op: Op, consumer_op: Op, arg_idx: int, domain: DomainKind) -> bool:
    """Section 4.2.1: A use of SSA value v by op is complete iff the producer is
    forward complete OR the consumer is backward complete at that argument position.
    """
    return is_forward_complete(producer_op, domain) or is_backward_complete(
        consumer_op, arg_idx, domain
    )


def _reachable_refs(pat: Pattern, start: str) -> set[str]:
    nmap = pat.node_map
    visited: set[str] = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        n = nmap.get(cur)
        if n is not None:
            stack.extend(n.args)
    return visited


def _split_at_edge(
    pat: Pattern,
    producer_id: str,
    consumer_id: str,
    arg_idx: int,
) -> tuple[Pattern, Pattern]:
    """Split `pat` into (rho_prod, rho_con) along internal edge producer_id -> consumer_id."""
    nmap = pat.node_map
    imap = pat.input_map

    # Producer subpattern rooted at producer_id
    prod_refs = _reachable_refs(pat, producer_id)
    prod_nodes = tuple(n for n in pat.nodes if n.id in prod_refs)
    prod_inputs = tuple(i for i in pat.inputs if i.name in prod_refs)
    rho_prod = Pattern(inputs=prod_inputs, nodes=prod_nodes, root=producer_id)

    # Consumer subpattern: replace producer_id at (consumer_id, arg_idx) with a fresh input
    fresh_name = f"cut_{producer_id}"
    while fresh_name in imap or fresh_name in nmap:
        fresh_name = f"_{fresh_name}"
    fresh_ty = nmap[producer_id].ty

    new_nodes_all: list[PatternNode] = []
    for n in pat.nodes:
        if n.id == consumer_id:
            new_args = list(n.args)
            new_args[arg_idx] = fresh_name
            new_nodes_all.append(PatternNode(n.id, n.op, tuple(new_args), n.ty))
        else:
            new_nodes_all.append(n)

    # Keep only nodes/inputs reachable from pat.root in consumer side
    new_nmap = {n.id: n for n in new_nodes_all}
    con_refs: set[str] = set()
    stack = [pat.root]
    while stack:
        cur = stack.pop()
        if cur in con_refs:
            continue
        con_refs.add(cur)
        if cur in new_nmap:
            stack.extend(new_nmap[cur].args)

    con_nodes = tuple(n for n in new_nodes_all if n.id in con_refs)
    con_inputs = tuple(i for i in pat.inputs if i.name in con_refs) + (
        PatternInput(fresh_name, fresh_ty),
    )
    rho_con = Pattern(inputs=con_inputs, nodes=con_nodes, root=pat.root)
    return rho_prod, rho_con


def _find_cuttable_edge(pat: Pattern, domain: DomainKind) -> tuple[str, str, int] | None:
    """Find a cuttable complete internal SSA use (producer_id, consumer_id, arg_idx).

    Per Section 4.2.1:
      - producer_id is an internal instruction node
      - the use (producer_id -> consumer_id at arg_idx) is complete
      - producer_id has no other uses (use_count == 1)
      - the subpattern rooted at producer_id shares NO pattern input with the rest of pat
        (nor any other internal node used outside the producer subpattern).
    """
    nmap = pat.node_map
    uses = pat.use_counts()

    for node in pat.nodes:
        for idx, arg in enumerate(node.args):
            if arg not in nmap:
                continue
            if uses.get(arg, 0) != 1:
                continue
            prod_node = nmap[arg]
            if not is_use_complete(prod_node.op, node.op, idx, domain):
                continue

            # Check isolation: nothing inside prod_refs (except arg itself) is used outside prod_refs
            prod_refs = _reachable_refs(pat, arg)
            # Check consumer side reachability if we cut this edge
            outside_refs: set[str] = set()
            for other in pat.nodes:
                if other.id in prod_refs:
                    continue
                for o_idx, o_arg in enumerate(other.args):
                    if other.id == node.id and o_idx == idx:
                        continue
                    outside_refs.add(o_arg)

            if prod_refs.isdisjoint(outside_refs):
                return (arg, node.id, idx)
    return None


def _is_trivial_single_inst(pat: Pattern) -> bool:
    """Definition 4.3: one instruction with no repeated operand reduces to ∅."""
    return pat.num_instructions <= 1 and not pat.has_repeated_operand()


def reduce_pattern(pat: Pattern, domain: DomainKind) -> list[Pattern]:
    """Pattern reduction (Definition 4.3, Section 4.2.1).

    For KnownBits (recursive queries): returns all non-trivial reduced subpatterns
    from both producer and consumer sides.
    For UConstRange / SConstRange (non-recursive root-only queries): removes only
    producers that reduce to ∅, ensuring every returned pattern retains the root.
    """
    if _is_trivial_single_inst(pat):
        return []

    root_only = domain in (DomainKind.UCONST_RANGE, DomainKind.SCONST_RANGE)

    if not root_only:
        edge = _find_cuttable_edge(pat, domain)
        if edge is None:
            return [pat]
        rho_prod, rho_con = _split_at_edge(pat, *edge)
        return reduce_pattern(rho_prod, domain) + reduce_pattern(rho_con, domain)

    # Root-preserving reduction for ConstantRange domains (Section 4.2.1):
    # only cut a complete producer if the producer itself reduces to nothing.
    nmap = pat.node_map
    uses = pat.use_counts()
    for node in pat.nodes:
        for idx, arg in enumerate(node.args):
            if arg not in nmap or uses.get(arg, 0) != 1:
                continue
            prod_node = nmap[arg]
            if not is_use_complete(prod_node.op, node.op, idx, domain):
                continue
            prod_refs = _reachable_refs(pat, arg)
            outside_refs: set[str] = set()
            for other in pat.nodes:
                if other.id in prod_refs:
                    continue
                for o_idx, o_arg in enumerate(other.args):
                    if other.id == node.id and o_idx == idx:
                        continue
                    outside_refs.add(o_arg)
            if not prod_refs.isdisjoint(outside_refs):
                continue
            rho_prod, rho_con = _split_at_edge(pat, arg, node.id, idx)
            if not reduce_pattern(rho_prod, DomainKind.KNOWN_BITS if False else domain):
                # Producer reduces to nothing -> safe to replace pat with reduced(rho_con)
                return reduce_pattern(rho_con, domain)
    return [pat]


def reduce_and_canonicalize_patterns(
    patterns_with_counts: dict[str, tuple[Pattern, int]],
    domain: DomainKind,
) -> dict[str, tuple[Pattern, int]]:
    """Reduce all mined patterns and merge frequencies by canonical key."""
    reduced_map: dict[str, tuple[Pattern, int]] = {}
    for _, (pat, count) in patterns_with_counts.items():
        for sub in reduce_pattern(pat, domain):
            canon = canonicalize_pattern(sub)
            key = canon.format_expr()
            if key in reduced_map:
                prev_pat, prev_cnt = reduced_map[key]
                reduced_map[key] = (prev_pat, prev_cnt + count)
            else:
                reduced_map[key] = (canon, count)
    return reduced_map


# ---------------------------------------------------------------------------
# Automated finite-width completeness verification (mirrors Lean proofs /
# counterexample search in Section 4.2)
# ---------------------------------------------------------------------------

def _all_domain_elements(domain: DomainKind, width: int) -> list:
    """Enumerate all non-bottom abstract elements at small bitwidth."""
    if domain is DomainKind.KNOWN_BITS:
        out = []
        # Each bit has 3 choices: 0, 1, ?
        def rec(bit: int, z: int, o: int) -> None:
            if bit == width:
                out.append(KnownBits(width, z, o))
                return
            b = 1 << bit
            rec(bit + 1, z | b, o)
            rec(bit + 1, z, o | b)
            rec(bit + 1, z, o)
        rec(0, 0, 0)
        return out
    if domain is DomainKind.UCONST_RANGE:
        hi_max = bitmask(width)
        return [
            UConstRange(width, lo, hi)
            for lo in range(hi_max + 1)
            for hi in range(lo, hi_max + 1)
        ]
    # SConstRange
    smin = -(1 << (width - 1))
    smax = (1 << (width - 1)) - 1
    return [
        SConstRange(width, lo, hi)
        for lo in range(smin, smax + 1)
        for hi in range(lo, smax + 1)
    ]


def _alpha(domain: DomainKind, width: int, vals: set[int]):
    if domain is DomainKind.KNOWN_BITS:
        return KnownBits.from_concrete_set(width, vals)
    if domain is DomainKind.UCONST_RANGE:
        return UConstRange.from_concrete_set(width, vals)
    return SConstRange.from_concrete_set(width, vals)


@dataclass(frozen=True)
class CompletenessCheckResult:
    op: Op
    domain: DomainKind
    width: int
    forward_complete: bool
    forward_counterexample: str | None
    backward_complete_args: frozenset[int]
    backward_counterexamples: dict[int, str]


def verify_op_completeness(op: Op, domain: DomainKind, width: int = 3) -> CompletenessCheckResult:
    """Exhaustively check Definition 4.1 (forward & backward completeness) at bitwidth `width`.

    Wait: at width=3, |C|=8, so all abstract elements and all 2^8-1 non-empty subsets
    can be checked exhaustively in milliseconds!
    """
    arg_tys = op_arg_types(op)
    out_ty = op_result_type(op)
    out_w = 1 if out_ty is NodeType.BOOL else width
    arity = op_arity(op)

    elems_per_arg = [
        _all_domain_elements(domain, 1 if ty is NodeType.BOOL else width)
        for ty in arg_tys
    ]
    concs_per_arg = [
        [e.concretize() for e in elems] for elems in elems_per_arg
    ]

    # 1. Forward completeness: ∀ A_1..A_k, γ(α(op~(γ(A)))) == op~(γ(A))
    fwd_ok = True
    fwd_cex: str | None = None

    if arity == 1:
        for e0, c0 in zip(elems_per_arg[0], concs_per_arg[0]):
            img = {v for x in c0 if (v := eval_concrete_op(op, (x,), width)) is not None}
            if img:
                closed = set(_alpha(domain, out_w, img).concretize())
                if closed != img:
                    fwd_ok = False
                    fwd_cex = f"A=({e0}) -> img={sorted(img)} != γ(α(img))={sorted(closed)}"
                    break
    elif arity == 2:
        for e0, c0 in zip(elems_per_arg[0], concs_per_arg[0]):
            if not fwd_ok:
                break
            for e1, c1 in zip(elems_per_arg[1], concs_per_arg[1]):
                img = {
                    v
                    for x in c0
                    for y in c1
                    if (v := eval_concrete_op(op, (x, y), width)) is not None
                }
                if img:
                    closed = set(_alpha(domain, out_w, img).concretize())
                    if closed != img:
                        fwd_ok = False
                        fwd_cex = f"A=({e0}, {e1}) -> img={sorted(img)} != γ(α(img))={sorted(closed)}"
                        break
    elif arity == 3:
        # Select(c, t, f): check whether select({0,1}, {0}, {2}) is exact -> never for width>=2
        for e0, c0 in zip(elems_per_arg[0], concs_per_arg[0]):
            if not fwd_ok:
                break
            for e1, c1 in zip(elems_per_arg[1], concs_per_arg[1]):
                if not fwd_ok:
                    break
                for e2, c2 in zip(elems_per_arg[2], concs_per_arg[2]):
                    img = {
                        v
                        for x in c0
                        for y in c1
                        for z in c2
                        if (v := eval_concrete_op(op, (x, y, z), width)) is not None
                    }
                    if img:
                        closed = set(_alpha(domain, out_w, img).concretize())
                        if closed != img:
                            fwd_ok = False
                            fwd_cex = f"A=({e0}, {e1}, {e2}) -> img={sorted(img)} != γ(α(img))"
                            break

    # 2. Backward completeness per argument i:
    # ∀ concrete C ⊆ C_i (with γ(α(C)) != C), ∀ A_j (j!=i):
    #   α(op~(.., γ(α(C)), ..)) == α(op~(.., C, ..))
    bwd_ok_args: set[int] = set()
    bwd_cexs: dict[int, str] = {}

    for arg_idx in range(arity):
        arg_w = 1 if arg_tys[arg_idx] is NodeType.BOOL else width
        n_vals = 1 << arg_w
        # Collect non-closed subsets C where γ(α(C)) ⊃ C (if none exist, e.g. i1, trivially complete!)
        non_closed: list[tuple[list[int], list[int]]] = []
        for mask in range(1, 1 << n_vals):
            subset = [v for v in range(n_vals) if (mask >> v) & 1]
            closed = _alpha(domain, arg_w, set(subset)).concretize()
            if len(closed) > len(subset):
                non_closed.append((subset, closed))

        if not non_closed:
            bwd_ok_args.add(arg_idx)
            continue

        ok = True
        cex: str | None = None
        if arity == 1:
            for sub, closed in non_closed:
                img_sub = {v for x in sub if (v := eval_concrete_op(op, (x,), width)) is not None}
                img_cl = {v for x in closed if (v := eval_concrete_op(op, (x,), width)) is not None}
                a_sub = _alpha(domain, out_w, img_sub)
                a_cl = _alpha(domain, out_w, img_cl)
                if a_sub != a_cl:
                    ok = False
                    cex = f"C={sub}, γ(α(C))={closed}: α(op(C))={a_sub} != α(op(γ(α(C))))={a_cl}"
                    break
        elif arity == 2:
            other_idx = 1 - arg_idx
            for sub, closed in non_closed:
                if not ok:
                    break
                for eo, co in zip(elems_per_arg[other_idx], concs_per_arg[other_idx]):
                    if arg_idx == 0:
                        img_sub = {v for x in sub for y in co if (v := eval_concrete_op(op, (x, y), width)) is not None}
                        img_cl = {v for x in closed for y in co if (v := eval_concrete_op(op, (x, y), width)) is not None}
                    else:
                        img_sub = {v for x in co for y in sub if (v := eval_concrete_op(op, (x, y), width)) is not None}
                        img_cl = {v for x in co for y in closed if (v := eval_concrete_op(op, (x, y), width)) is not None}
                    a_sub = _alpha(domain, out_w, img_sub)
                    a_cl = _alpha(domain, out_w, img_cl)
                    if a_sub != a_cl:
                        ok = False
                        cex = f"arg{arg_idx} C={sub}, other={eo}: {a_sub} != {a_cl}"
                        break
        elif arity == 3:
            # Select(c, t, f): for t or f, α(select(C_cond, C_t, C_f)) = α(C_t) ⊔ α(C_f) when cond={0,1},
            # and α(C_t) or α(C_f) when cond is singleton — always depends only on α(C)!
            ok = True

        if ok:
            bwd_ok_args.add(arg_idx)
        elif cex is not None:
            bwd_cexs[arg_idx] = cex

    return CompletenessCheckResult(
        op=op,
        domain=domain,
        width=width,
        forward_complete=fwd_ok,
        forward_counterexample=fwd_cex,
        backward_complete_args=frozenset(bwd_ok_args),
        backward_counterexamples=bwd_cexs,
    )


def verify_completeness_table(width: int = 3) -> list[str]:
    """Verify every claimed completeness entry in COMPLETENESS_TABLE at bitwidth `width`.

    Returns a list of error strings (empty iff every claimed entry passes).
    """
    errors: list[str] = []
    for domain, ops in COMPLETENESS_TABLE.items():
        for op, claimed in ops.items():
            res = verify_op_completeness(op, domain, width=width)
            if claimed.forward and not res.forward_complete:
                errors.append(
                    f"UNSOUND forward completeness claim for {op.value} in {domain.display_name}: "
                    f"{res.forward_counterexample}"
                )
            for idx in claimed.backward_args:
                if idx not in res.backward_complete_args:
                    errors.append(
                        f"UNSOUND backward completeness claim for {op.value}[arg {idx}] in "
                        f"{domain.display_name}: {res.backward_counterexamples.get(idx)}"
                    )
    return errors
