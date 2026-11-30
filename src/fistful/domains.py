"""Abstract domains for lightweight integer static analysis.

Implements the three lattice domains from SimplyTheBest (POPL 2027, Section 3.1):
  - KnownBits (equivalent to Linux eBPF verifier tnum)
  - UConstRange (non-wrapping unsigned integer interval lattice)
  - SConstRange (non-wrapping signed integer interval lattice)

Plus a sound ReducedProduct combining all three domains for discharging
static analysis safety obligations (div-by-zero, shift-UB, buffer-OOB,
alignment, integer overflow, and assertions).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from enum import Enum
from typing import Any, Protocol, Self


class DomainKind(str, Enum):
    KNOWN_BITS = "kb"
    UCONST_RANGE = "ucr"
    SCONST_RANGE = "scr"

    @property
    def display_name(self) -> str:
        return {
            DomainKind.KNOWN_BITS: "KnownBits",
            DomainKind.UCONST_RANGE: "UConstRange",
            DomainKind.SCONST_RANGE: "SConstRange",
        }[self]


def bitmask(width: int) -> int:
    if width <= 0:
        raise ValueError(f"bitwidth must be positive, got {width}")
    return (1 << width) - 1


def to_unsigned(val: int, width: int) -> int:
    return val & bitmask(width)


def to_signed(val: int, width: int) -> int:
    u = val & bitmask(width)
    sign_bit = 1 << (width - 1)
    return u - (1 << width) if (u & sign_bit) else u


def signed_min(width: int) -> int:
    return -(1 << (width - 1))


def signed_max(width: int) -> int:
    return (1 << (width - 1)) - 1


class AbstractValue(Protocol):
    width: int

    @property
    def is_bottom(self) -> bool: ...

    @property
    def is_top(self) -> bool: ...

    def leq(self, other: Self) -> bool: ...

    def meet(self, other: Self) -> Self: ...

    def join(self, other: Self) -> Self: ...

    def contains(self, concrete_unsigned: int) -> bool: ...

    def precision_bits(self) -> float: ...

    def to_dict(self) -> dict[str, Any]: ...


@dataclass(frozen=True)
class KnownBits:
    """Tristate bitvector domain: each bit is known 0, known 1, or unknown (?).

    When (zeros & ones) != 0, the element represents bottom (empty concrete set).
    Canonical bottom has zeros == ones == bitmask(width).
    """

    width: int
    zeros: int
    ones: int

    def __post_init__(self) -> None:
        m = bitmask(self.width)
        z = self.zeros & m
        o = self.ones & m
        if z & o:
            object.__setattr__(self, "zeros", m)
            object.__setattr__(self, "ones", m)
        else:
            object.__setattr__(self, "zeros", z)
            object.__setattr__(self, "ones", o)

    @classmethod
    def top(cls, width: int) -> KnownBits:
        return cls(width, 0, 0)

    @classmethod
    def bottom(cls, width: int) -> KnownBits:
        m = bitmask(width)
        return cls(width, m, m)

    @classmethod
    def constant(cls, width: int, value: int) -> KnownBits:
        m = bitmask(width)
        u = value & m
        return cls(width, (~u) & m, u)

    @classmethod
    def from_str(cls, s: str) -> KnownBits:
        """Parse MSB-first tristate string like '??00', '0110', or '⊥8'."""
        s = s.strip().replace("_", "")
        if s.startswith("⊥") or s.startswith("bot:"):
            w = int(s[1:] if s.startswith("⊥") else s[4:])
            return cls.bottom(w)
        width = len(s)
        zeros = 0
        ones = 0
        for ch in s:
            zeros <<= 1
            ones <<= 1
            if ch == "0":
                zeros |= 1
            elif ch == "1":
                ones |= 1
            elif ch in ("?", "x", "X"):
                pass
            else:
                raise ValueError(f"Invalid KnownBits char {ch!r} in {s!r}")
        return cls(width, zeros, ones)

    @classmethod
    def from_concrete_set(cls, width: int, values: list[int] | set[int]) -> KnownBits:
        if not values:
            return cls.bottom(width)
        m = bitmask(width)
        all_ones = m
        all_zeros = m
        for v in values:
            u = v & m
            all_ones &= u
            all_zeros &= (~u) & m
        return cls(width, all_zeros, all_ones)

    @property
    def is_bottom(self) -> bool:
        return (self.zeros & self.ones) != 0

    @property
    def is_top(self) -> bool:
        return self.zeros == 0 and self.ones == 0

    @property
    def is_constant(self) -> bool:
        return (not self.is_bottom) and ((self.zeros | self.ones) == bitmask(self.width))

    @property
    def constant_value(self) -> int | None:
        return self.ones if self.is_constant else None

    @property
    def is_zero(self) -> bool:
        return (not self.is_bottom) and self.zeros == bitmask(self.width)

    @property
    def is_non_zero(self) -> bool:
        return self.is_bottom or (self.ones != 0)

    @property
    def is_non_negative(self) -> bool:
        if self.is_bottom:
            return True
        return bool((self.zeros >> (self.width - 1)) & 1)

    @property
    def is_negative(self) -> bool:
        if self.is_bottom:
            return True
        return bool((self.ones >> (self.width - 1)) & 1)

    def count_trailing_zeros(self) -> int:
        if self.is_bottom:
            return self.width
        count = 0
        z = self.zeros
        while count < self.width and (z & 1):
            count += 1
            z >>= 1
        return count

    def count_leading_zeros(self) -> int:
        if self.is_bottom:
            return self.width
        count = 0
        for i in range(self.width - 1, -1, -1):
            if (self.zeros >> i) & 1:
                count += 1
            else:
                break
        return count

    def leq(self, other: KnownBits) -> bool:
        """Return True iff self ⊑ other (γ(self) ⊆ γ(other))."""
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return True
        if other.is_bottom:
            return False
        return (other.zeros & ~self.zeros) == 0 and (other.ones & ~self.ones) == 0

    def meet(self, other: KnownBits) -> KnownBits:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        return KnownBits(self.width, self.zeros | other.zeros, self.ones | other.ones)

    def join(self, other: KnownBits) -> KnownBits:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
        return KnownBits(self.width, self.zeros & other.zeros, self.ones & other.ones)

    def contains(self, concrete_unsigned: int) -> bool:
        if self.is_bottom:
            return False
        u = concrete_unsigned & bitmask(self.width)
        return (u & self.zeros) == 0 and (u & self.ones) == self.ones

    def concretize(self) -> list[int]:
        """Enumerate concrete values (only for small bitwidths)."""
        if self.is_bottom:
            return []
        m = bitmask(self.width)
        unknown = m & ~(self.zeros | self.ones)
        unknown_bits = [i for i in range(self.width) if (unknown >> i) & 1]
        if len(unknown_bits) > 16:
            raise ValueError(f"Too many unknown bits ({len(unknown_bits)}) to concretize")
        out: list[int] = []
        base = self.ones
        for mask_idx in range(1 << len(unknown_bits)):
            val = base
            for bit_pos, b in enumerate(unknown_bits):
                if (mask_idx >> bit_pos) & 1:
                    val |= 1 << b
            out.append(val)
        return out

    def precision_bits(self) -> float:
        if self.is_bottom:
            return float(self.width)
        return float((self.zeros | self.ones).bit_count())

    def to_str(self) -> str:
        if self.is_bottom:
            return f"⊥{self.width}"
        chars = []
        for i in range(self.width - 1, -1, -1):
            if (self.zeros >> i) & 1:
                chars.append("0")
            elif (self.ones >> i) & 1:
                chars.append("1")
            else:
                chars.append("?")
        return "".join(chars)

    def __str__(self) -> str:
        if self.width <= 16 or self.is_bottom:
            return self.to_str()
        return f"KB{self.width}(z=0x{self.zeros:x},o=0x{self.ones:x})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": DomainKind.KNOWN_BITS.value,
            "width": self.width,
            "zeros": self.zeros,
            "ones": self.ones,
            "str": self.to_str() if self.width <= 64 else None,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> KnownBits:
        return cls(int(d["width"]), int(d["zeros"]), int(d["ones"]))


@dataclass(frozen=True)
class UConstRange:
    """Non-wrapping unsigned integer interval [lo, hi] over [0, 2^width - 1]."""

    width: int
    lo: int
    hi: int
    is_bottom: bool = False

    def __post_init__(self) -> None:
        m = bitmask(self.width)
        if self.is_bottom or self.lo > self.hi:
            object.__setattr__(self, "lo", 1)
            object.__setattr__(self, "hi", 0)
            object.__setattr__(self, "is_bottom", True)
        else:
            lo = max(0, min(m, self.lo))
            hi = max(0, min(m, self.hi))
            if lo > hi:
                object.__setattr__(self, "lo", 1)
                object.__setattr__(self, "hi", 0)
                object.__setattr__(self, "is_bottom", True)
            else:
                object.__setattr__(self, "lo", lo)
                object.__setattr__(self, "hi", hi)
                object.__setattr__(self, "is_bottom", False)

    @classmethod
    def top(cls, width: int) -> UConstRange:
        return cls(width, 0, bitmask(width), False)

    @classmethod
    def bottom(cls, width: int) -> UConstRange:
        return cls(width, 1, 0, True)

    @classmethod
    def constant(cls, width: int, value: int) -> UConstRange:
        u = to_unsigned(value, width)
        return cls(width, u, u, False)

    @classmethod
    def from_concrete_set(cls, width: int, values: list[int] | set[int]) -> UConstRange:
        if not values:
            return cls.bottom(width)
        m = bitmask(width)
        us = [v & m for v in values]
        return cls(width, min(us), max(us), False)

    @property
    def is_top(self) -> bool:
        return (not self.is_bottom) and self.lo == 0 and self.hi == bitmask(self.width)

    @property
    def is_constant(self) -> bool:
        return (not self.is_bottom) and self.lo == self.hi

    @property
    def constant_value(self) -> int | None:
        return self.lo if self.is_constant else None

    @property
    def is_non_zero(self) -> bool:
        return self.is_bottom or self.lo > 0

    def leq(self, other: UConstRange) -> bool:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return True
        if other.is_bottom:
            return False
        return other.lo <= self.lo and self.hi <= other.hi

    def meet(self, other: UConstRange) -> UConstRange:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom or other.is_bottom:
            return UConstRange.bottom(self.width)
        lo = max(self.lo, other.lo)
        hi = min(self.hi, other.hi)
        if lo > hi:
            return UConstRange.bottom(self.width)
        return UConstRange(self.width, lo, hi, False)

    def join(self, other: UConstRange) -> UConstRange:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
        return UConstRange(self.width, min(self.lo, other.lo), max(self.hi, other.hi), False)

    def contains(self, concrete_unsigned: int) -> bool:
        if self.is_bottom:
            return False
        u = to_unsigned(concrete_unsigned, self.width)
        return self.lo <= u <= self.hi

    def concretize(self) -> list[int]:
        if self.is_bottom:
            return []
        if (self.hi - self.lo) > 65536:
            raise ValueError("Range too large to concretize")
        return list(range(self.lo, self.hi + 1))

    def precision_bits(self) -> float:
        """Fractional bits of precision: width - log2(|γ(r)|) (Section 6.3)."""
        if self.is_bottom:
            return float(self.width)
        size = self.hi - self.lo + 1
        return float(self.width) - math.log2(size)

    def __str__(self) -> str:
        if self.is_bottom:
            return f"u⊥{self.width}"
        return f"u{self.width}[{self.lo}, {self.hi}]"

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": DomainKind.UCONST_RANGE.value,
            "width": self.width,
            "lo": self.lo,
            "hi": self.hi,
            "is_bottom": self.is_bottom,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> UConstRange:
        return cls(int(d["width"]), int(d["lo"]), int(d["hi"]), bool(d.get("is_bottom", False)))


@dataclass(frozen=True)
class SConstRange:
    """Non-wrapping signed integer interval [lo, hi] over [-2^(w-1), 2^(w-1)-1]."""

    width: int
    lo: int
    hi: int
    is_bottom: bool = False

    def __post_init__(self) -> None:
        smin = signed_min(self.width)
        smax = signed_max(self.width)
        if self.is_bottom or self.lo > self.hi:
            object.__setattr__(self, "lo", 1)
            object.__setattr__(self, "hi", 0)
            object.__setattr__(self, "is_bottom", True)
        else:
            lo = max(smin, min(smax, self.lo))
            hi = max(smin, min(smax, self.hi))
            if lo > hi:
                object.__setattr__(self, "lo", 1)
                object.__setattr__(self, "hi", 0)
                object.__setattr__(self, "is_bottom", True)
            else:
                object.__setattr__(self, "lo", lo)
                object.__setattr__(self, "hi", hi)
                object.__setattr__(self, "is_bottom", False)

    @classmethod
    def top(cls, width: int) -> SConstRange:
        return cls(width, signed_min(width), signed_max(width), False)

    @classmethod
    def bottom(cls, width: int) -> SConstRange:
        return cls(width, 1, 0, True)

    @classmethod
    def constant(cls, width: int, value: int) -> SConstRange:
        s = to_signed(value, width)
        return cls(width, s, s, False)

    @classmethod
    def from_concrete_set(cls, width: int, values: list[int] | set[int]) -> SConstRange:
        if not values:
            return cls.bottom(width)
        ss = [to_signed(v, width) for v in values]
        return cls(width, min(ss), max(ss), False)

    @property
    def is_top(self) -> bool:
        return (
            (not self.is_bottom)
            and self.lo == signed_min(self.width)
            and self.hi == signed_max(self.width)
        )

    @property
    def is_constant(self) -> bool:
        return (not self.is_bottom) and self.lo == self.hi

    @property
    def constant_value(self) -> int | None:
        return to_unsigned(self.lo, self.width) if self.is_constant else None

    @property
    def is_non_zero(self) -> bool:
        return self.is_bottom or self.lo > 0 or self.hi < 0

    def leq(self, other: SConstRange) -> bool:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return True
        if other.is_bottom:
            return False
        return other.lo <= self.lo and self.hi <= other.hi

    def meet(self, other: SConstRange) -> SConstRange:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom or other.is_bottom:
            return SConstRange.bottom(self.width)
        lo = max(self.lo, other.lo)
        hi = min(self.hi, other.hi)
        if lo > hi:
            return SConstRange.bottom(self.width)
        return SConstRange(self.width, lo, hi, False)

    def join(self, other: SConstRange) -> SConstRange:
        if self.width != other.width:
            raise ValueError(f"Width mismatch: {self.width} vs {other.width}")
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
        return SConstRange(self.width, min(self.lo, other.lo), max(self.hi, other.hi), False)

    def contains(self, concrete_unsigned: int) -> bool:
        if self.is_bottom:
            return False
        s = to_signed(concrete_unsigned, self.width)
        return self.lo <= s <= self.hi

    def concretize(self) -> list[int]:
        if self.is_bottom:
            return []
        if (self.hi - self.lo) > 65536:
            raise ValueError("Range too large to concretize")
        return [to_unsigned(s, self.width) for s in range(self.lo, self.hi + 1)]

    def precision_bits(self) -> float:
        if self.is_bottom:
            return float(self.width)
        size = self.hi - self.lo + 1
        return float(self.width) - math.log2(size)

    def __str__(self) -> str:
        if self.is_bottom:
            return f"s⊥{self.width}"
        return f"s{self.width}[{self.lo}, {self.hi}]"

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": DomainKind.SCONST_RANGE.value,
            "width": self.width,
            "lo": self.lo,
            "hi": self.hi,
            "is_bottom": self.is_bottom,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> SConstRange:
        return cls(int(d["width"]), int(d["lo"]), int(d["hi"]), bool(d.get("is_bottom", False)))


DomainVal = KnownBits | UConstRange | SConstRange


def domain_top(kind: DomainKind, width: int) -> DomainVal:
    if kind is DomainKind.KNOWN_BITS:
        return KnownBits.top(width)
    if kind is DomainKind.UCONST_RANGE:
        return UConstRange.top(width)
    return SConstRange.top(width)


def domain_bottom(kind: DomainKind, width: int) -> DomainVal:
    if kind is DomainKind.KNOWN_BITS:
        return KnownBits.bottom(width)
    if kind is DomainKind.UCONST_RANGE:
        return UConstRange.bottom(width)
    return SConstRange.bottom(width)


def domain_constant(kind: DomainKind, width: int, value: int) -> DomainVal:
    if kind is DomainKind.KNOWN_BITS:
        return KnownBits.constant(width, value)
    if kind is DomainKind.UCONST_RANGE:
        return UConstRange.constant(width, value)
    return SConstRange.constant(width, value)


def domain_from_dict(d: dict[str, Any]) -> DomainVal:
    kind = DomainKind(d["domain"])
    if kind is DomainKind.KNOWN_BITS:
        return KnownBits.from_dict(d)
    if kind is DomainKind.UCONST_RANGE:
        return UConstRange.from_dict(d)
    return SConstRange.from_dict(d)


def _kb_from_unsigned_interval(width: int, lo: int, hi: int) -> KnownBits:
    """Common high-bit prefix shared by every integer in [lo, hi]."""
    m = bitmask(width)
    diff = (lo ^ hi) & m
    if diff == 0:
        return KnownBits.constant(width, lo)
    k = diff.bit_length()
    common_mask = m ^ ((1 << k) - 1)
    ones = lo & common_mask
    zeros = (~lo) & common_mask
    return KnownBits(width, zeros, ones)


def _kb_to_ucr(kb: KnownBits) -> UConstRange:
    if kb.is_bottom:
        return UConstRange.bottom(kb.width)
    m = bitmask(kb.width)
    return UConstRange(kb.width, kb.ones, (~kb.zeros) & m)


def _kb_to_scr(kb: KnownBits) -> SConstRange:
    if kb.is_bottom:
        return SConstRange.bottom(kb.width)
    m = bitmask(kb.width)
    sign_mask = 1 << (kb.width - 1)
    if (kb.zeros & sign_mask) or (kb.ones & sign_mask):
        # Sign bit is known: unsigned order agrees with signed order.
        return SConstRange(
            kb.width,
            to_signed(kb.ones, kb.width),
            to_signed((~kb.zeros) & m, kb.width),
        )
    # Sign bit unknown: min has sign=1 & unknown low bits=0; max has sign=0 & unknown low bits=1.
    lo_u = kb.ones | sign_mask
    hi_u = ((~kb.zeros) & m) & (~sign_mask)
    return SConstRange(kb.width, to_signed(lo_u, kb.width), to_signed(hi_u, kb.width))


@dataclass(frozen=True)
class ReducedProduct:
    """Sound reduced product of KnownBits x UConstRange x SConstRange.

    Used by the static analysis safety checkers to combine bit-level alignment/mask
    facts with signed and unsigned interval bounds.
    """

    kb: KnownBits
    ucr: UConstRange
    scr: SConstRange

    @property
    def width(self) -> int:
        return self.kb.width

    @property
    def is_bottom(self) -> bool:
        return self.kb.is_bottom or self.ucr.is_bottom or self.scr.is_bottom

    @classmethod
    def top(cls, width: int) -> ReducedProduct:
        return cls(KnownBits.top(width), UConstRange.top(width), SConstRange.top(width))

    @classmethod
    def bottom(cls, width: int) -> ReducedProduct:
        return cls(KnownBits.bottom(width), UConstRange.bottom(width), SConstRange.bottom(width))

    @classmethod
    def constant(cls, width: int, value: int) -> ReducedProduct:
        return cls(
            KnownBits.constant(width, value),
            UConstRange.constant(width, value),
            SConstRange.constant(width, value),
        )

    def get(self, kind: DomainKind) -> DomainVal:
        if kind is DomainKind.KNOWN_BITS:
            return self.kb
        if kind is DomainKind.UCONST_RANGE:
            return self.ucr
        return self.scr

    def reduce(self) -> ReducedProduct:
        """Mutual sound reduction across KnownBits, UConstRange, and SConstRange."""
        kb, ucr, scr = self.kb, self.ucr, self.scr
        w = kb.width
        sign_bit = 1 << (w - 1)
        for _ in range(3):
            if kb.is_bottom or ucr.is_bottom or scr.is_bottom:
                return ReducedProduct.bottom(w)
            prev = (kb, ucr, scr)

            # 1. KB -> UCR, SCR
            ucr = ucr.meet(_kb_to_ucr(kb))
            scr = scr.meet(_kb_to_scr(kb))
            if ucr.is_bottom or scr.is_bottom:
                return ReducedProduct.bottom(w)

            # 2. UCR -> KB, SCR
            kb = kb.meet(_kb_from_unsigned_interval(w, ucr.lo, ucr.hi))
            if ucr.hi < sign_bit:
                scr = scr.meet(SConstRange(w, ucr.lo, ucr.hi))
            elif ucr.lo >= sign_bit:
                scr = scr.meet(SConstRange(w, to_signed(ucr.lo, w), to_signed(ucr.hi, w)))

            if kb.is_bottom or scr.is_bottom:
                return ReducedProduct.bottom(w)

            # 3. SCR -> KB, UCR
            if scr.lo >= 0:
                ucr = ucr.meet(UConstRange(w, scr.lo, scr.hi))
                kb = kb.meet(_kb_from_unsigned_interval(w, scr.lo, scr.hi))
            elif scr.hi < 0:
                u_lo = to_unsigned(scr.lo, w)
                u_hi = to_unsigned(scr.hi, w)
                ucr = ucr.meet(UConstRange(w, u_lo, u_hi))
                kb = kb.meet(_kb_from_unsigned_interval(w, u_lo, u_hi))

            if kb.is_bottom or ucr.is_bottom or scr.is_bottom:
                return ReducedProduct.bottom(w)
            if (kb, ucr, scr) == prev:
                break
        return ReducedProduct(kb, ucr, scr)

    def meet(self, other: ReducedProduct) -> ReducedProduct:
        return ReducedProduct(
            self.kb.meet(other.kb),
            self.ucr.meet(other.ucr),
            self.scr.meet(other.scr),
        ).reduce()

    def join(self, other: ReducedProduct) -> ReducedProduct:
        return ReducedProduct(
            self.kb.join(other.kb),
            self.ucr.join(other.ucr),
            self.scr.join(other.scr),
        ).reduce()

    def contains(self, concrete_unsigned: int) -> bool:
        return (
            self.kb.contains(concrete_unsigned)
            and self.ucr.contains(concrete_unsigned)
            and self.scr.contains(concrete_unsigned)
        )

    @property
    def is_non_zero(self) -> bool:
        return self.kb.is_non_zero or self.ucr.is_non_zero or self.scr.is_non_zero

    def is_aligned_to(self, alignment: int) -> bool:
        """True iff every concrete value is a multiple of power-of-two alignment."""
        if alignment <= 1:
            return True
        if (alignment & (alignment - 1)) != 0:
            raise ValueError(f"Alignment must be a power of 2, got {alignment}")
        if self.is_bottom:
            return True
        required_tz = alignment.bit_length() - 1
        return self.kb.count_trailing_zeros() >= required_tz
