"""Sound built-in per-instruction abstract transformers (baseline analyzer).

Implements per-instruction abstract transformers for KnownBits, UConstRange,
and SConstRange (analogous to LLVM's per-instruction ComputeKnownBits /
ConstantRange rules in Figure 2, without hand-coded multi-instruction idioms).
"""

from __future__ import annotations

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
from .ir import NodeType, Op, eval_concrete_op, op_result_type


def _kb_add_carry(a: KnownBits, b: KnownBits, carry_in: int) -> KnownBits:
    """LLVM's classic sound KnownBits carry-propagating adder (a + b + carry_in)."""
    w = a.width
    m = bitmask(w)
    a_min = a.ones
    a_max = (~a.zeros) & m
    b_min = b.ones
    b_max = (~b.zeros) & m
    min_sum = (a_min + b_min + carry_in) & m
    max_sum = (a_max + b_max + carry_in) & m
    # Carries that could differ between min and max sums
    possible_carry = min_sum ^ max_sum
    known_carry_xor = a.ones ^ b.ones
    unknown = (~(a.zeros | a.ones) | ~(b.zeros | b.ones) | possible_carry) & m
    # Bits that cannot be affected by uncertain inputs or carries:
    # Actually use exact bit-by-bit sound carry interval propagation (provably sound):
    c_min = carry_in
    c_max = carry_in
    zeros = 0
    ones = 0
    for i in range(w):
        am0 = (a.ones >> i) & 1
        am1 = 0 if ((a.zeros >> i) & 1) else 1
        bm0 = (b.ones >> i) & 1
        bm1 = 0 if ((b.zeros >> i) & 1) else 1
        s_min = am0 + bm0 + c_min
        s_max = am1 + bm1 + c_max
        if s_min == s_max:
            if s_min & 1:
                ones |= 1 << i
            else:
                zeros |= 1 << i
        elif (s_max - s_min) == 2 and (s_min & 1) == (s_max & 1):
            # Only possible if all values have same parity (actually s_min..s_max is contiguous,
            # so parity varies whenever s_max > s_min).
            pass
        c_min = s_min >> 1
        c_max = s_max >> 1
    _ = known_carry_xor
    _ = unknown
    return KnownBits(w, zeros, ones)


def _eval_kb_op(op: Op, args: tuple[KnownBits, ...], width: int) -> KnownBits:
    out_w = 1 if op_result_type(op) is NodeType.BOOL else width
    if any(a.is_bottom for a in args):
        return KnownBits.bottom(out_w)

    # Constant folding fast-path
    if all(a.is_constant for a in args):
        c_args = tuple(int(a.constant_value) for a in args)  # type: ignore[arg-type]
        res = eval_concrete_op(op, c_args, width)
        if res is None:
            return KnownBits.bottom(out_w)
        return KnownBits.constant(out_w, res)

    m = bitmask(width)

    if op is Op.AND:
        a, b = args
        return KnownBits(width, a.zeros | b.zeros, a.ones & b.ones)

    if op in (Op.OR, Op.OR_DISJOINT):
        a, b = args
        if op is Op.OR_DISJOINT and (a.ones & b.ones):
            return KnownBits.bottom(width)
        return KnownBits(width, a.zeros & b.zeros, a.ones | b.ones)

    if op is Op.XOR:
        a, b = args
        z = (a.zeros & b.zeros) | (a.ones & b.ones)
        o = (a.zeros & b.ones) | (a.ones & b.zeros)
        return KnownBits(width, z, o)

    if op is Op.NOT:
        a = args[0]
        return KnownBits(width, a.ones, a.zeros)

    if op is Op.NEG:
        a = args[0]
        return _kb_add_carry(KnownBits(width, a.ones, a.zeros), KnownBits.constant(width, 0), 1)

    if op in (Op.ADD, Op.ADD_NSW, Op.ADD_NUW, Op.ADD_NSW_NUW):
        a, b = args
        return _kb_add_carry(a, b, 0)

    if op in (Op.SUB, Op.SUB_NSW, Op.SUB_NUW, Op.SUB_NSW_NUW):
        a, b = args
        return _kb_add_carry(a, KnownBits(width, b.ones, b.zeros), 1)

    if op in (Op.MUL, Op.MUL_NSW, Op.MUL_NUW, Op.MUL_NSW_NUW):
        a, b = args
        tz = min(width, a.count_trailing_zeros() + b.count_trailing_zeros())
        zeros = (1 << tz) - 1 if tz > 0 else 0
        ones = 1 if ((a.ones & 1) and (b.ones & 1)) else 0
        return KnownBits(width, zeros, ones)

    if op in (Op.UDIV, Op.UDIV_EXACT):
        a, b = args
        if b.is_zero:
            return KnownBits.bottom(width)
        # Upper bound on quotient: a_max // max(1, b_min)
        a_max = (~a.zeros) & m
        b_min = max(1, b.ones)
        q_max = a_max // b_min
        lz = width - q_max.bit_length() if q_max > 0 else width
        zeros = m ^ ((1 << (width - lz)) - 1) if lz > 0 else 0
        return KnownBits(width, zeros, 0)

    if op is Op.UREM:
        a, b = args
        if b.is_zero:
            return KnownBits.bottom(width)
        # Result < b_max and <= a_max; also preserves common trailing zeros of a and b
        a_max = (~a.zeros) & m
        b_max = (~b.zeros) & m
        r_max = min(a_max, max(0, b_max - 1))
        lz = width - r_max.bit_length() if r_max > 0 else width
        hi_zeros = m ^ ((1 << (width - lz)) - 1) if lz > 0 else 0
        tz = min(a.count_trailing_zeros(), b.count_trailing_zeros())
        lo_zeros = (1 << tz) - 1 if tz > 0 else 0
        return KnownBits(width, hi_zeros | lo_zeros, 0)

    if op is Op.SREM:
        a, b = args
        if b.is_zero:
            return KnownBits.bottom(width)
        # If a and b both have trailing zeros, srem(a, b) also has at least min(tz(a), tz(b)) trailing zeros
        tz = min(a.count_trailing_zeros(), b.count_trailing_zeros())
        lo_zeros = (1 << tz) - 1 if tz > 0 else 0
        # If a is known non-negative, result is non-negative
        sign_zero = (1 << (width - 1)) if a.is_non_negative else 0
        return KnownBits(width, lo_zeros | sign_zero, 0)

    if op in (Op.SHL, Op.SHL_NSW, Op.SHL_NUW, Op.SHL_NSW_NUW):
        a, b = args
        if b.is_constant:
            sh = int(b.constant_value)  # type: ignore[arg-type]
            if sh >= width:
                return KnownBits.bottom(width)
            zeros = ((a.zeros << sh) | ((1 << sh) - 1)) & m
            ones = (a.ones << sh) & m
            return KnownBits(width, zeros, ones)
        # Minimum shift amount is b.ones
        min_sh = b.ones
        if min_sh >= width:
            return KnownBits.bottom(width)
        lo_zeros = (1 << min_sh) - 1 if min_sh > 0 else 0
        return KnownBits(width, lo_zeros, 0)

    if op in (Op.LSHR, Op.LSHR_EXACT):
        a, b = args
        if b.is_constant:
            sh = int(b.constant_value)  # type: ignore[arg-type]
            if sh >= width:
                return KnownBits.bottom(width)
            hi_zeros = m ^ ((1 << (width - sh)) - 1) if sh > 0 else 0
            zeros = (a.zeros >> sh) | hi_zeros
            ones = a.ones >> sh
            return KnownBits(width, zeros, ones)
        min_sh = b.ones
        if min_sh >= width:
            return KnownBits.bottom(width)
        hi_zeros = m ^ ((1 << (width - min_sh)) - 1) if min_sh > 0 else 0
        return KnownBits(width, hi_zeros, 0)

    if op in (Op.ASHR, Op.ASHR_EXACT):
        a, b = args
        if b.is_constant:
            sh = int(b.constant_value)  # type: ignore[arg-type]
            if sh >= width:
                return KnownBits.bottom(width)
            hi_mask = m ^ ((1 << (width - sh)) - 1) if sh > 0 else 0
            zeros = a.zeros >> sh
            ones = a.ones >> sh
            if a.is_non_negative:
                zeros |= hi_mask
            elif a.is_negative:
                ones |= hi_mask
            return KnownBits(width, zeros, ones)
        return KnownBits.top(width)

    if op is Op.SELECT:
        c, t, f = args
        if c.is_constant:
            return t if c.constant_value == 1 else f
        return t.join(f)

    if op is Op.ZEXT:
        c = args[0]
        hi_zeros = m ^ 1
        return KnownBits(width, hi_zeros | (c.zeros & 1), c.ones & 1)

    if op is Op.SEXT:
        c = args[0]
        if c.is_constant:
            return KnownBits.constant(width, m if c.constant_value == 1 else 0)
        return KnownBits.top(width)

    if op is Op.TRUNC:
        a = args[0]
        return KnownBits(1, a.zeros & 1, a.ones & 1)

    if op is Op.ABS:
        a = args[0]
        if a.is_non_negative:
            return a
        if a.is_negative:
            return _eval_kb_op(Op.NEG, (a,), width)
        # Note: abs(INT_MIN) = INT_MIN, so sign bit is NOT guaranteed 0 unless a != INT_MIN!
        tz = a.count_trailing_zeros()
        return KnownBits(width, (1 << tz) - 1 if tz > 0 else 0, 0)

    if op in (Op.UMIN, Op.UMAX, Op.SMIN, Op.SMAX):
        a, b = args
        return a.join(b)

    if op in (
        Op.ICMP_EQ, Op.ICMP_NE,
        Op.ICMP_ULT, Op.ICMP_ULE, Op.ICMP_UGT, Op.ICMP_UGE,
        Op.ICMP_SLT, Op.ICMP_SLE, Op.ICMP_SGT, Op.ICMP_SGE,
    ):
        a, b = args
        if op is Op.ICMP_EQ:
            if (a.zeros & b.ones) or (a.ones & b.zeros):
                return KnownBits.constant(1, 0)
            return KnownBits.top(1)
        if op is Op.ICMP_NE:
            if (a.zeros & b.ones) or (a.ones & b.zeros):
                return KnownBits.constant(1, 1)
            return KnownBits.top(1)
        a_umin, a_umax = a.ones, (~a.zeros) & m
        b_umin, b_umax = b.ones, (~b.zeros) & m
        if op is Op.ICMP_ULT:
            if a_umax < b_umin:
                return KnownBits.constant(1, 1)
            if a_umin >= b_umax:
                return KnownBits.constant(1, 0)
        elif op is Op.ICMP_ULE:
            if a_umax <= b_umin:
                return KnownBits.constant(1, 1)
            if a_umin > b_umax:
                return KnownBits.constant(1, 0)
        elif op is Op.ICMP_UGT:
            if a_umin > b_umax:
                return KnownBits.constant(1, 1)
            if a_umax <= b_umin:
                return KnownBits.constant(1, 0)
        elif op is Op.ICMP_UGE:
            if a_umin >= b_umax:
                return KnownBits.constant(1, 1)
            if a_umax < b_umin:
                return KnownBits.constant(1, 0)
        return KnownBits.top(1)

    return KnownBits.top(out_w)


def _eval_ucr_op(op: Op, args: tuple[UConstRange, ...], width: int) -> UConstRange:
    out_w = 1 if op_result_type(op) is NodeType.BOOL else width
    if any(a.is_bottom for a in args):
        return UConstRange.bottom(out_w)

    if all(a.is_constant for a in args):
        c_args = tuple(int(a.constant_value) for a in args)  # type: ignore[arg-type]
        res = eval_concrete_op(op, c_args, width)
        if res is None:
            return UConstRange.bottom(out_w)
        return UConstRange.constant(out_w, res)

    m = bitmask(width)

    if op in (Op.ADD, Op.ADD_NSW, Op.ADD_NUW, Op.ADD_NSW_NUW):
        a, b = args
        lo = a.lo + b.lo
        hi = a.hi + b.hi
        if op in (Op.ADD_NUW, Op.ADD_NSW_NUW):
            if lo > m:
                return UConstRange.bottom(width)
            return UConstRange(width, lo, min(hi, m))
        if hi <= m:
            return UConstRange(width, lo, hi)
        if lo > m:
            return UConstRange(width, lo - (m + 1), hi - (m + 1))
        return UConstRange.top(width)

    if op in (Op.SUB, Op.SUB_NSW, Op.SUB_NUW, Op.SUB_NSW_NUW):
        a, b = args
        if op in (Op.SUB_NUW, Op.SUB_NSW_NUW):
            if a.hi < b.lo:
                return UConstRange.bottom(width)
            return UConstRange(width, max(0, a.lo - b.hi), a.hi - b.lo)
        if a.lo >= b.hi:
            return UConstRange(width, a.lo - b.hi, a.hi - b.lo)
        if a.hi < b.lo:
            return UConstRange(width, (a.lo - b.hi) & m, (a.hi - b.lo) & m)
        return UConstRange.top(width)

    if op in (Op.MUL, Op.MUL_NSW, Op.MUL_NUW, Op.MUL_NSW_NUW):
        a, b = args
        lo = a.lo * b.lo
        hi = a.hi * b.hi
        if op in (Op.MUL_NUW, Op.MUL_NSW_NUW):
            if lo > m:
                return UConstRange.bottom(width)
            return UConstRange(width, lo, min(hi, m))
        if hi <= m:
            return UConstRange(width, lo, hi)
        return UConstRange.top(width)

    if op in (Op.UDIV, Op.UDIV_EXACT):
        a, b = args
        if b.hi == 0:
            return UConstRange.bottom(width)
        b_lo = max(1, b.lo)
        return UConstRange(width, a.lo // b.hi, a.hi // b_lo)

    if op is Op.UREM:
        a, b = args
        if b.hi == 0:
            return UConstRange.bottom(width)
        if a.hi < b.lo:
            return a
        return UConstRange(width, 0, min(a.hi, b.hi - 1))

    if op is Op.AND:
        a, b = args
        return UConstRange(width, 0, min(a.hi, b.hi))

    if op in (Op.OR, Op.OR_DISJOINT):
        a, b = args
        # Sound upper bound: all bits up to max(a.hi, b.hi).bit_length()
        hi_bits = max(a.hi, b.hi).bit_length()
        hi_ub = ((1 << hi_bits) - 1) if hi_bits > 0 else 0
        return UConstRange(width, max(a.lo, b.lo), min(m, hi_ub))

    if op is Op.XOR:
        a, b = args
        hi_bits = max(a.hi, b.hi).bit_length()
        hi_ub = ((1 << hi_bits) - 1) if hi_bits > 0 else 0
        return UConstRange(width, 0, min(m, hi_ub))

    if op is Op.NOT:
        a = args[0]
        return UConstRange(width, m - a.hi, m - a.lo)

    if op in (Op.SHL, Op.SHL_NSW, Op.SHL_NUW, Op.SHL_NSW_NUW):
        a, b = args
        if b.lo >= width:
            return UConstRange.bottom(width)
        b_hi = min(b.hi, width - 1)
        if op in (Op.SHL_NUW, Op.SHL_NSW_NUW):
            lo = a.lo << b.lo
            if lo > m:
                return UConstRange.bottom(width)
            return UConstRange(width, lo, min(m, a.hi << b_hi))
        if (a.hi << b_hi) <= m:
            return UConstRange(width, a.lo << b.lo, a.hi << b_hi)
        return UConstRange.top(width)

    if op in (Op.LSHR, Op.LSHR_EXACT):
        a, b = args
        if b.lo >= width:
            return UConstRange.bottom(width)
        b_hi = min(b.hi, width - 1)
        return UConstRange(width, a.lo >> b_hi, a.hi >> b.lo)

    if op is Op.UMIN:
        a, b = args
        return UConstRange(width, min(a.lo, b.lo), min(a.hi, b.hi))

    if op is Op.UMAX:
        a, b = args
        return UConstRange(width, max(a.lo, b.lo), max(a.hi, b.hi))

    if op is Op.SELECT:
        c, t, f = args
        if c.is_constant:
            return t if c.constant_value == 1 else f
        return t.join(f)

    if op is Op.ZEXT:
        c = args[0]
        return UConstRange(width, c.lo, c.hi)

    if op is Op.SEXT:
        c = args[0]
        if c.is_constant:
            return UConstRange.constant(width, m if c.lo == 1 else 0)
        return UConstRange.top(width)

    if op is Op.TRUNC:
        a = args[0]
        if a.is_constant:
            return UConstRange.constant(1, a.lo & 1)
        return UConstRange.top(1)

    if op is Op.ICMP_EQ:
        a, b = args
        if a.hi < b.lo or b.hi < a.lo:
            return UConstRange.constant(1, 0)
        return UConstRange.top(1)
    if op is Op.ICMP_NE:
        a, b = args
        if a.hi < b.lo or b.hi < a.lo:
            return UConstRange.constant(1, 1)
        return UConstRange.top(1)
    if op is Op.ICMP_ULT:
        a, b = args
        if a.hi < b.lo:
            return UConstRange.constant(1, 1)
        if a.lo >= b.hi:
            return UConstRange.constant(1, 0)
        return UConstRange.top(1)
    if op is Op.ICMP_ULE:
        a, b = args
        if a.hi <= b.lo:
            return UConstRange.constant(1, 1)
        if a.lo > b.hi:
            return UConstRange.constant(1, 0)
        return UConstRange.top(1)
    if op is Op.ICMP_UGT:
        a, b = args
        if a.lo > b.hi:
            return UConstRange.constant(1, 1)
        if a.hi <= b.lo:
            return UConstRange.constant(1, 0)
        return UConstRange.top(1)
    if op is Op.ICMP_UGE:
        a, b = args
        if a.lo >= b.hi:
            return UConstRange.constant(1, 1)
        if a.hi < b.lo:
            return UConstRange.constant(1, 0)
        return UConstRange.top(1)

    return UConstRange.top(out_w)


def _eval_scr_op(op: Op, args: tuple[SConstRange, ...], width: int) -> SConstRange:
    out_w = 1 if op_result_type(op) is NodeType.BOOL else width
    if any(a.is_bottom for a in args):
        return SConstRange.bottom(out_w)

    if all(a.is_constant for a in args):
        c_args = tuple(int(a.constant_value) for a in args)  # type: ignore[arg-type]
        res = eval_concrete_op(op, c_args, width)
        if res is None:
            return SConstRange.bottom(out_w)
        return SConstRange.constant(out_w, res)

    smin = signed_min(width)
    smax = signed_max(width)

    if op in (Op.ADD, Op.ADD_NSW, Op.ADD_NUW, Op.ADD_NSW_NUW):
        a, b = args
        lo = a.lo + b.lo
        hi = a.hi + b.hi
        if op in (Op.ADD_NSW, Op.ADD_NSW_NUW):
            if hi < smin or lo > smax:
                return SConstRange.bottom(width)
            return SConstRange(width, max(smin, lo), min(smax, hi))
        if smin <= lo and hi <= smax:
            return SConstRange(width, lo, hi)
        return SConstRange.top(width)

    if op in (Op.SUB, Op.SUB_NSW, Op.SUB_NUW, Op.SUB_NSW_NUW):
        a, b = args
        lo = a.lo - b.hi
        hi = a.hi - b.lo
        if op in (Op.SUB_NSW, Op.SUB_NSW_NUW):
            if hi < smin or lo > smax:
                return SConstRange.bottom(width)
            return SConstRange(width, max(smin, lo), min(smax, hi))
        if smin <= lo and hi <= smax:
            return SConstRange(width, lo, hi)
        return SConstRange.top(width)

    if op in (Op.MUL, Op.MUL_NSW, Op.MUL_NUW, Op.MUL_NSW_NUW):
        a, b = args
        prods = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
        lo, hi = min(prods), max(prods)
        if op in (Op.MUL_NSW, Op.MUL_NSW_NUW):
            if hi < smin or lo > smax:
                return SConstRange.bottom(width)
            return SConstRange(width, max(smin, lo), min(smax, hi))
        if smin <= lo and hi <= smax:
            return SConstRange(width, lo, hi)
        return SConstRange.top(width)

    if op is Op.NEG:
        a = args[0]
        if a.lo > smin:
            return SConstRange(width, -a.hi, -a.lo)
        return SConstRange.top(width)

    if op is Op.NOT:
        a = args[0]
        return SConstRange(width, -a.hi - 1, -a.lo - 1)

    if op is Op.ABS:
        a = args[0]
        if a.lo >= 0:
            return a
        if a.hi <= 0 and a.lo > smin:
            return SConstRange(width, -a.hi, -a.lo)
        if a.lo > smin:
            return SConstRange(width, 0, max(-a.lo, a.hi))
        return SConstRange.top(width)

    if op is Op.SMIN:
        a, b = args
        return SConstRange(width, min(a.lo, b.lo), min(a.hi, b.hi))

    if op is Op.SMAX:
        a, b = args
        return SConstRange(width, max(a.lo, b.lo), max(a.hi, b.hi))

    if op in (Op.ASHR, Op.ASHR_EXACT):
        a, b = args
        if b.lo >= 0 and b.lo < width:
            b_hi = min(b.hi, width - 1)
            corners = [a.lo >> b.lo, a.lo >> b_hi, a.hi >> b.lo, a.hi >> b_hi]
            return SConstRange(width, min(corners), max(corners))
        return SConstRange.top(width)

    if op is Op.SELECT:
        c, t, f = args
        if c.is_constant:
            return t if c.constant_value == 1 else f
        return t.join(f)

    if op is Op.ZEXT:
        c = args[0]
        # In SConstRange(width=1), 0 is 0 and 1 is -1!
        vals = {0 if s == 0 else 1 for s in range(c.lo, c.hi + 1)}
        return SConstRange(width, min(vals), max(vals))

    if op is Op.SEXT:
        c = args[0]
        vals = {0 if s == 0 else -1 for s in range(c.lo, c.hi + 1)}
        return SConstRange(width, min(vals), max(vals))

    if op is Op.TRUNC:
        a = args[0]
        if a.is_constant:
            return SConstRange.constant(1, to_unsigned(a.lo, width) & 1)
        return SConstRange.top(1)

    if op is Op.ICMP_EQ:
        a, b = args
        if a.hi < b.lo or b.hi < a.lo:
            return SConstRange.constant(1, 0)
        return SConstRange.top(1)
    if op is Op.ICMP_NE:
        a, b = args
        if a.hi < b.lo or b.hi < a.lo:
            return SConstRange.constant(1, 1)
        return SConstRange.top(1)
    if op is Op.ICMP_SLT:
        a, b = args
        if a.hi < b.lo:
            return SConstRange.constant(1, 1)
        if a.lo >= b.hi:
            return SConstRange.constant(1, 0)
        return SConstRange.top(1)
    if op is Op.ICMP_SLE:
        a, b = args
        if a.hi <= b.lo:
            return SConstRange.constant(1, 1)
        if a.lo > b.hi:
            return SConstRange.constant(1, 0)
        return SConstRange.top(1)
    if op is Op.ICMP_SGT:
        a, b = args
        if a.lo > b.hi:
            return SConstRange.constant(1, 1)
        if a.hi <= b.lo:
            return SConstRange.constant(1, 0)
        return SConstRange.top(1)
    if op is Op.ICMP_SGE:
        a, b = args
        if a.lo >= b.hi:
            return SConstRange.constant(1, 1)
        if a.hi < b.lo:
            return SConstRange.constant(1, 0)
        return SConstRange.top(1)

    return SConstRange.top(out_w)


def eval_base_op(op: Op, domain: DomainKind, width: int, args: tuple[DomainVal, ...]) -> DomainVal:
    """Evaluate built-in sound per-instruction abstract transformer."""
    if domain is DomainKind.KNOWN_BITS:
        return _eval_kb_op(op, args, width)  # type: ignore[arg-type]
    if domain is DomainKind.UCONST_RANGE:
        return _eval_ucr_op(op, args, width)  # type: ignore[arg-type]
    return _eval_scr_op(op, args, width)  # type: ignore[arg-type]
