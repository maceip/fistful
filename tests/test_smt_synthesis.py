"""Tests for Bitwuzla SMT best transformer synthesis, pruning, and soundness auditing."""

from __future__ import annotations

from fistful.domains import DomainKind, KnownBits, UConstRange
from fistful.ir import Op, PatternBuilder
from fistful.smt import SMTSynthesizer
from fistful.tables import (
    LookupTableTransformer,
    TableEntry,
    prune_cross_pattern,
    prune_intra_table,
    synthesize_pattern_table,
)


def test_paper_headline_pattern_x_sub_nsw_x_srem_y() -> None:
    """POPL 2027 Section 2 & Fig. 1:
      pat(x, y) = x -nsw (x % y)
    On (x=????, y=??00): seq returns ????, composite best returns ??00!
    On (x=???1, y=0110): seq returns ???0 == composite -> dropped (E1).
    On (x=????, y=1100): subsumed by E2 (x=????, y=??00) -> pruned (E3).
    """
    pb = PatternBuilder()
    x, y = pb.var("x"), pb.var("y")
    r = pb.op(Op.SREM, x, y)
    o = pb.op(Op.SUB_NSW, x, r)
    pat = pb.build(o)

    synth = SMTSynthesizer()
    e1_in = (KnownBits.from_str("???1"), KnownBits.from_str("0110"))
    e2_in = (KnownBits.from_str("????"), KnownBits.from_str("??00"))
    e3_in = (KnownBits.from_str("????"), KnownBits.from_str("1100"))

    res_e2 = synth.synthesize_best(pat, DomainKind.KNOWN_BITS, 4, e2_in)
    assert res_e2.output == KnownBits.from_str("??00")
    assert synth.eval_sequential_best(pat, DomainKind.KNOWN_BITS, 4, e2_in) == KnownBits.from_str("????")
    assert synth.verify_entry_sound(pat, 4, e2_in, res_e2.output)

    tbl = synthesize_pattern_table(
        pat,
        DomainKind.KNOWN_BITS,
        4,
        {e1_in: 10, e2_in: 50, e3_in: 20},
        synth,
        verify_soundness=True,
    )
    # E1 dropped (seq == comp), E3 pruned by intra-table subsumption under E2!
    assert len(tbl.entries) == 1
    assert tbl.entries[0].inputs == e2_in
    assert tbl.entries[0].output == KnownBits.from_str("??00")
    assert tbl.stats.pruned_intra == 1
    # Lookup generalizes beyond exact match: E3 is still answered with ??00!
    assert tbl.lookup(e3_in) == KnownBits.from_str("??00")


def test_paper_section1_x_and_x_minus_1() -> None:
    """POPL 2027 Section 1.1: x & (x - 1) always clears LSB (output is even)."""
    pb = PatternBuilder()
    x = pb.var("x")
    one = pb.var("c")
    sub = pb.op(Op.SUB, x, one)
    and_n = pb.op(Op.AND, x, sub)
    pat = pb.build(and_n)

    synth = SMTSynthesizer()
    inp = (KnownBits.top(8), KnownBits.constant(8, 1))
    res = synth.synthesize_best(pat, DomainKind.KNOWN_BITS, 8, inp)
    assert res.output == KnownBits.from_str("???????0")
    assert synth.verify_entry_sound(pat, 8, inp, res.output)


def test_paper_section6_clamav_select_and_cmake_udiv() -> None:
    """POPL 2027 Section 6.1: ClamAV select(ult(x, 4), x, 0) and CMake udiv(sub(a, 1), a)."""
    synth = SMTSynthesizer()

    # ClamAV: select(icmp_ult(x, 4), x, 0)
    pb1 = PatternBuilder()
    x, c4, c0 = pb1.var("x"), pb1.var("c4"), pb1.var("c0")
    cond = pb1.op(Op.ICMP_ULT, x, c4)
    sel = pb1.op(Op.SELECT, cond, x, c0)
    p_clam = pb1.build(sel)

    in_kb = (KnownBits.top(8), KnownBits.constant(8, 4), KnownBits.constant(8, 0))
    res_kb = synth.synthesize_best(p_clam, DomainKind.KNOWN_BITS, 8, in_kb)
    assert res_kb.output == KnownBits.from_str("000000??")

    in_ucr = (UConstRange.top(8), UConstRange.constant(8, 4), UConstRange.constant(8, 0))
    res_ucr = synth.synthesize_best(p_clam, DomainKind.UCONST_RANGE, 8, in_ucr)
    assert res_ucr.output == UConstRange(8, 0, 3)

    # CMake: udiv(sub(a, 1), a) -> always 0!
    pb2 = PatternBuilder()
    a, c1 = pb2.var("a"), pb2.var("c1")
    am1 = pb2.op(Op.SUB, a, c1)
    q = pb2.op(Op.UDIV, am1, a)
    p_cmake = pb2.build(q)

    in_cmake = (KnownBits.top(8), KnownBits.constant(8, 1))
    res_cmake = synth.synthesize_best(p_cmake, DomainKind.KNOWN_BITS, 8, in_cmake)
    assert res_cmake.output == KnownBits.constant(8, 0)


def test_cross_pattern_subsumption_pruning() -> None:
    """POPL 2027 Definition 3.12: entry in specific pattern subsumed by subpattern table."""
    synth = SMTSynthesizer()

    # Subpattern: sub_nsw(x', y') with an entry <(??00, ??00) -> ??00>
    pb_sub = PatternBuilder()
    xp, yp = pb_sub.var("x0"), pb_sub.var("x1")
    p_sub = pb_sub.build(pb_sub.op(Op.SUB_NSW, xp, yp))
    t_sub = LookupTableTransformer(
        pattern=p_sub,
        domain=DomainKind.KNOWN_BITS,
        width=4,
        entries=[
            TableEntry(
                inputs=(KnownBits.from_str("??00"), KnownBits.from_str("??00")),
                output=KnownBits.from_str("??00"),
            )
        ],
    )

    # Specific pattern: sub_nsw(x, srem(x, y)) with E4 = <(??00, 1100) -> ??00> and E2 = <(????, ??00) -> ??00>
    pb_pat = PatternBuilder()
    x, y = pb_pat.var("x0"), pb_pat.var("x1")
    r = pb_pat.op(Op.SREM, x, y)
    p_pat = pb_pat.build(pb_pat.op(Op.SUB_NSW, x, r))
    t_pat = LookupTableTransformer(
        pattern=p_pat,
        domain=DomainKind.KNOWN_BITS,
        width=4,
        entries=[
            TableEntry(
                inputs=(KnownBits.from_str("??00"), KnownBits.from_str("1100")),
                output=KnownBits.from_str("??00"),
            ),
            TableEntry(
                inputs=(KnownBits.from_str("????"), KnownBits.from_str("??00")),
                output=KnownBits.from_str("??00"),
            ),
        ],
    )

    pruned = prune_cross_pattern([t_sub, t_pat], synth)
    assert pruned == 1
    assert len(t_pat.entries) == 1
    assert t_pat.entries[0].inputs == (KnownBits.from_str("????"), KnownBits.from_str("??00"))
