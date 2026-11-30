"""Tests for completeness theory, pattern reduction (POPL 2027 Section 4.2), and canonicalization."""

from __future__ import annotations

from fistful.completeness import reduce_pattern, verify_completeness_table
from fistful.domains import DomainKind
from fistful.ir import NodeType, Op, PatternBuilder, canonicalize_pattern, match_pattern


def test_paper_example1_cut_complete_producer() -> None:
    """POPL 2027 Section 4.2.1 Example 1 (p. 16):
      a = u & v
      b = w ^ a
      c = x - y
      o = b + c
    Should cut away the complete producer `b` and reduce to `o' = z + (x' - y')`.
    """
    pb = PatternBuilder()
    u, v, w, x, y = [pb.var(n) for n in ("u", "v", "w", "x", "y")]
    a = pb.op(Op.AND, u, v, name="a")
    b = pb.op(Op.XOR, w, a, name="b")
    c = pb.op(Op.SUB, x, y, name="c")
    o = pb.op(Op.ADD, b, c, name="o")
    pat = pb.build(o)

    reduced = reduce_pattern(pat, DomainKind.KNOWN_BITS)
    assert len(reduced) == 1
    canon = canonicalize_pattern(reduced[0])
    assert canon.num_instructions == 2
    assert canon.format_expr() == "add(x0, sub(x1, x2))"


def test_paper_example2_discard_backward_complete_root() -> None:
    """POPL 2027 Section 4.2.1 Example 2 (pp. 16-17):
      a = x / y; b = a - z
      c = u * v; d = c + w
      o = b ^ d
    Root XOR is backward complete in KnownBits -> splits into two 2-inst patterns.
    """
    pb = PatternBuilder()
    x, y, z, u, v, w = [pb.var(n) for n in ("x", "y", "z", "u", "v", "w")]
    a = pb.op(Op.UDIV, x, y, name="a")
    b = pb.op(Op.SUB, a, z, name="b")
    c = pb.op(Op.MUL, u, v, name="c")
    d = pb.op(Op.ADD, c, w, name="d")
    o = pb.op(Op.XOR, b, d, name="o")
    pat = pb.build(o)

    reduced = reduce_pattern(pat, DomainKind.KNOWN_BITS)
    exprs = {canonicalize_pattern(r).format_expr() for r in reduced}
    assert exprs == {"sub(udiv(x0, x1), x2)", "add(x0, mul(x1, x2))"}


def test_paper_example3_ssa_reuse_blocks_cut() -> None:
    """POPL 2027 Section 4.2.1 Example 3 (p. 17):
      a = x & y
      o = a ^ x
    `&` is forward complete, but `x` is shared across `a` and `o` -> MUST NOT cut!
    """
    pb = PatternBuilder()
    x = pb.var("x")
    y = pb.var("y")
    a = pb.op(Op.AND, x, y, name="a")
    o = pb.op(Op.XOR, a, x, name="o")
    pat = pb.build(o)

    reduced = reduce_pattern(pat, DomainKind.KNOWN_BITS)
    assert len(reduced) == 1
    assert reduced[0].num_instructions == 2
    assert reduced[0].has_repeated_operand()


def test_compositionally_complete_pattern_reduces_to_empty() -> None:
    """POPL 2027 Fig. 1: `x & y & z` is compositionally complete in KnownBits -> empty!"""
    pb = PatternBuilder()
    x, y, z = pb.var("x"), pb.var("y"), pb.var("z")
    t = pb.op(Op.AND, x, y)
    o = pb.op(Op.AND, t, z)
    pat = pb.build(o)

    assert reduce_pattern(pat, DomainKind.KNOWN_BITS) == []


def test_canonicalization_commutativity_icmp_alpha() -> None:
    # Build select(icmp_ugt(b, a), c, d) vs select(icmp_ult(a, b), c, d)
    pb1 = PatternBuilder()
    a1, b1, c1, d1 = pb1.var("p"), pb1.var("q"), pb1.var("r"), pb1.var("s")
    cmp1 = pb1.op(Op.ICMP_UGT, b1, a1)
    sel1 = pb1.op(Op.SELECT, cmp1, c1, d1)
    p1 = canonicalize_pattern(pb1.build(sel1))

    pb2 = PatternBuilder()
    a2, b2, c2, d2 = pb2.var("x"), pb2.var("y"), pb2.var("z"), pb2.var("w")
    cmp2 = pb2.op(Op.ICMP_ULT, a2, b2)
    sel2 = pb2.op(Op.SELECT, cmp2, c2, d2)
    p2 = canonicalize_pattern(pb2.build(sel2))

    assert p1.format_expr() == p2.format_expr()
    assert match_pattern(p1, p2) is not None


def test_completeness_table_verified_at_width_3() -> None:
    errors = verify_completeness_table(width=3)
    assert errors == []
