"""Outward transfer certificate for the unit-activity honeycomb cylinder.

The cylinder, pair gate and strip enclosure are from jh005479-sudo at
https://github.com/jh005479-sudo/open-math-agents/tree/41b5c2b175d7910d81857fa3e8700f6a49ebd81b/research-previews/physics/honeycomb-monomer-dimer
This verifier uses two integer limbs and certifies the ratio inequalities by
direct convolution of short integer words.
"""

from fractions import Fraction
import json

import numpy as np


LIMB_BITS = 48
LIMB_MASK = (1 << LIMB_BITS) - 1
TILE = 1 << 15
RATIO_BITS = 96


def gates(work, n, parity):
    for pos in range(parity, 2 * n, 2):
        if pos + 1 == 2 * n:
            parts = work.reshape(2, -1, 2)
            yield tuple(parts[i, :, j].reshape(-1, 1) for i in range(2) for j in range(2))
        else:
            stride = 1 << pos
            parts = work.reshape(-1, 4, stride)
            yield tuple(parts[:, index, :] for index in range(4))


def store_quotient(hi, lo, sum_hi, sum_lo, bits, offset):
    sum_lo += offset
    sum_hi += sum_lo >> LIMB_BITS
    lo[:] = ((sum_hi & ((1 << bits) - 1)) << (LIMB_BITS - bits)) | ((sum_lo & LIMB_MASK) >> bits)
    np.right_shift(sum_hi, bits, out=hi)


def column(hi, lo, n, parity, upward):
    scale = 0
    for high, low in zip(gates(hi, n, parity), gates(lo, n, parity)):
        max_hi = int(hi.max())
        if 13 * max_hi + 13 >= 1 << 64:
            raise ArithmeticError("local high limb exceeds 64 bits")
        power = 1 if max_hi <= 1 << 57 else 2
        scale += power
        if upward is None:
            offset_a, offset_b = 1 << (power + 1), 1 << (power - 1)
        elif upward:
            offset_a, offset_b = (1 << (power + 2)) - 1, (1 << power) - 1
        else:
            offset_a, offset_b = 0, 0

        rows, cols = high[0].shape
        step = max(1, TILE // cols)
        for row in range(0, rows, step):
            for start in range(0, cols, TILE):
                region = np.s_[row:row + step, start:start + TILE]
                ah, bh, ch, dh = (part[region] for part in high)
                al, bl, cl, dl = (part[region] for part in low)
                old_ah, old_al = ah.copy(), al.copy()
                old_bh, old_bl = bh.copy(), bl.copy()
                store_quotient(ah, al, (ah << 3) + ((bh + ch) << 1) + dh,
                               (al << 3) + ((bl + cl) << 1) + dl, power + 2, offset_a)
                twice_ah, twice_al = old_ah << 1, old_al << 1
                store_quotient(bh, bl, twice_ah + ch, twice_al + cl, power, offset_b)
                store_quotient(ch, cl, twice_ah + old_bh, twice_al + old_bl, power, offset_b)
                carry = (old_al << (2 - power)) >> LIMB_BITS
                dh[:] = (old_ah << (2 - power)) + carry
                dl[:] = (old_al << (2 - power)) & LIMB_MASK
    return scale


def normalize(hi, lo):
    shift = 58 - int(hi.max()).bit_length()
    if not -LIMB_BITS < shift < LIMB_BITS:
        raise ArithmeticError("normalization shift outside limb support")
    if shift > 0:
        hi <<= shift
        hi |= lo >> (LIMB_BITS - shift)
        lo <<= shift
        lo &= LIMB_MASK
    elif shift < 0:
        lo >>= -shift
        lo |= (hi & ((1 << -shift) - 1)) << (LIMB_BITS + shift)
        hi >>= -shift


def wide_word(hi, lo, position):
    return (int(hi[position]) << LIMB_BITS) + int(lo[position])


def verify_ratios(num_hi, num_lo, den_hi, den_lo, ratio, upward):
    """Prove every component ratio lies on the claimed side of a dyadic endpoint."""
    word = 24
    mask = (1 << word) - 1
    places = RATIO_BITS // word
    if not 0 < ratio < 8 << RATIO_BITS:
        raise ArithmeticError("ratio outside supported range")
    factors = [(ratio >> shift) & mask for shift in range(0, RATIO_BITS + 1, word)]

    for start in range(0, len(num_hi), TILE):
        stop = start + TILE
        nh, nl = num_hi[start:stop], num_lo[start:stop]
        dh, dl = den_hi[start:stop], den_lo[start:stop]
        num = ((nl & mask).astype(np.int64), (nl >> word).astype(np.int64),
               (nh & mask).astype(np.int64), ((nh >> word) & mask).astype(np.int64),
               (nh >> (2 * word)).astype(np.int64))
        den = ((dl & mask).astype(np.int64), (dl >> word).astype(np.int64),
               (dh & mask).astype(np.int64), ((dh >> word) & mask).astype(np.int64),
               (dh >> (2 * word)).astype(np.int64))

        # For the lower bound check ratio*den - 2^RATIO_BITS*num - 1 < 0.
        # For the upper bound check ratio*den - 2^RATIO_BITS*num >= 0.
        carry = np.full(len(nh), 0 if upward else -1, dtype=np.int64)
        digits = max(len(den) + len(factors) - 1, len(num) + places)
        for digit in range(digits):
            for index in range(max(0, digit + 1 - len(den)), min(digit + 1, len(factors))):
                carry += factors[index] * den[digit - index]
            if places <= digit:
                carry -= num[digit - places]
            carry >>= word

        violates_bound = carry.min() < 0 if upward else carry.max() >= 0
        if violates_bound:
            return False
    return True


def spectral(n, iterations):
    hi = np.full(4 ** n, 1 << 57, dtype=np.uint64)
    lo = np.zeros_like(hi)
    for _ in range(iterations):
        for parity in (0, 1):
            column(hi, lo, n, parity, None)
            normalize(hi, lo)
    if int(hi.min()) < 1 or int(hi.max()) >= 1 << 58:
        raise ArithmeticError("invalid positive integer witness")

    den_hi, den_lo = hi.copy(), lo.copy()
    denominator = wide_word(den_hi, den_lo, 0)
    result = []
    for upward in (False, True):
        np.copyto(hi, den_hi)
        np.copyto(lo, den_lo)
        scale = column(hi, lo, n, 0, upward) + column(hi, lo, n, 1, upward)
        estimate = (wide_word(hi, lo, 0) << RATIO_BITS) // denominator
        margin = 4
        while margin <= (1 << 20):
            bound = estimate + margin if upward else estimate - margin
            if verify_ratios(hi, lo, den_hi, den_lo, bound, upward):
                result.append(Fraction(bound << scale, 1 << RATIO_BITS))
                break
            margin <<= 3
        else:
            raise ArithmeticError("eigenvector witness failed to verify at requested precision")
    return tuple(result)


def log_small(x):
    if not 1 <= x <= 2:
        raise ArithmeticError("reduced logarithm argument outside [1,2]")
    t = (x - 1) / (x + 1)
    square = t * t
    term = t
    total = Fraction(0)
    for j in range(32):
        total += 2 * term / (2 * j + 1)
        term *= square
    return total, total + 2 * term / (65 * (1 - square))


def log_bounds(x):
    if x < 1:
        raise ArithmeticError("logarithm argument below one")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << k:
        k -= 1
    lo, hi = log_small(x / (1 << k))
    l2, h2 = log_small(Fraction(2))
    return lo + k * l2, hi + k * h2


def enclosure(n, iterations=26):
    lower_n, upper_n = spectral(n, iterations)
    _, upper_prev = spectral(n - 1, iterations)
    return log_bounds(lower_n / upper_prev)[0] / 4, log_bounds(upper_n)[1] / (4 * n)


def decimal_interval(lower, upper, digits=28):
    unit = 10 ** digits
    lo = lower.numerator * unit // lower.denominator
    hi = -(-upper.numerator * unit // upper.denominator)
    if not 0 <= lo <= hi < unit:
        raise ArithmeticError("entropy outside the supported decimal interval")
    return [f"0.{lo:0{digits}d}", f"0.{hi:0{digits}d}"]


if __name__ == '__main__':
    print(json.dumps({"interval": decimal_interval(*enclosure(12))}))
