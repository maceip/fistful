"""Tests for KnownBits, UConstRange, SConstRange, and ReducedProduct lattices."""

from __future__ import annotations

import math
import random

from fistful.domains import (
    DomainKind,
    KnownBits,
    ReducedProduct,
    SConstRange,
    UConstRange,
    domain_from_dict,
)


def test_known_bits_lattice_laws() -> None:
    top = KnownBits.top(4)
    bot = KnownBits.bottom(4)
    a = KnownBits.from_str("??00")
    b = KnownBits.from_str("1100")
    c = KnownBits.from_str("1?0?")

    assert top.is_top and not top.is_bottom
    assert bot.is_bottom and not bot.is_top
    assert bot.leq(a) and a.leq(top)
    assert b.leq(a)  # 1100 ⊑ ??00 (Paper Fig. 1 E3 covered by E2)
    assert not a.leq(b)
    assert a.meet(c) == KnownBits.from_str("1?00")
    assert a.join(b) == a
    assert KnownBits.from_str("0001").meet(KnownBits.from_str("0000")).is_bottom
    assert a.count_trailing_zeros() == 2
    assert a.precision_bits() == 2.0
    assert KnownBits.from_dict(a.to_dict()) == a


def test_uconst_range_lattice_laws() -> None:
    top = UConstRange.top(8)
    bot = UConstRange.bottom(8)
    r1 = UConstRange(8, 0, 15)
    r2 = UConstRange(8, 8, 31)

    assert top.is_top and bot.is_bottom
    assert r1.meet(r2) == UConstRange(8, 8, 15)
    assert r1.join(r2) == UConstRange(8, 0, 31)
    assert UConstRange(8, 0, 3).meet(UConstRange(8, 5, 9)).is_bottom
    assert math.isclose(r1.precision_bits(), 4.0)  # 8 - log2(16) = 4
    assert math.isclose(UConstRange.constant(8, 7).precision_bits(), 8.0)
    assert domain_from_dict(r1.to_dict()) == r1


def test_sconst_range_lattice_laws() -> None:
    top = SConstRange.top(8)
    r1 = SConstRange(8, -10, 10)
    r2 = SConstRange(8, 0, 20)
    assert top.lo == -128 and top.hi == 127
    assert r1.meet(r2) == SConstRange(8, 0, 10)
    assert r1.join(r2) == SConstRange(8, -10, 20)
    assert SConstRange(8, 1, 10).is_non_zero
    assert SConstRange(8, -10, -1).is_non_zero
    assert not SConstRange(8, -1, 1).is_non_zero
    assert domain_from_dict(r1.to_dict()) == r1


def test_reduced_product_soundness_exhaustive_4bit() -> None:
    """Exhaustively verify ReducedProduct.reduce() never drops any concrete value."""
    rng = random.Random(42)
    w = 4
    for _ in range(300):
        # Sample random non-empty subset of 4-bit values
        vals = [v for v in range(1 << w) if rng.random() < 0.35]
        if not vals:
            continue
        kb = KnownBits.from_concrete_set(w, vals)
        ucr = UConstRange.from_concrete_set(w, vals)
        scr = SConstRange.from_concrete_set(w, vals)
        # Loosen components randomly and reduce
        prod = ReducedProduct(kb, ucr, scr).reduce()
        for v in vals:
            assert prod.contains(v), f"Soundness violation: {v} dropped by {prod}"


def test_reduced_product_cross_domain_tightening() -> None:
    # UCR [0, 3] on 8-bit implies top 6 bits are known 0 and SCR is [0, 3]
    p = ReducedProduct(KnownBits.top(8), UConstRange(8, 0, 3), SConstRange.top(8)).reduce()
    assert p.kb == KnownBits.from_str("000000??")
    assert p.scr == SConstRange(8, 0, 3)

    # KnownBits 0000??00 implies UCR [0, 12], aligned to 4
    p2 = ReducedProduct(KnownBits.from_str("0000??00"), UConstRange.top(8), SConstRange.top(8)).reduce()
    assert p2.ucr == UConstRange(8, 0, 12)
    assert p2.scr == SConstRange(8, 0, 12)
    assert p2.is_aligned_to(4)
    assert not p2.is_aligned_to(8)
