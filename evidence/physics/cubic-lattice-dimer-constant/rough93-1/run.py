"""Directed integer transfer certificate for the simple cubic dimer entropy."""

import json
import sys
from fractions import Fraction
from math import gcd

import numpy as np


DEN = 128
BITS = 53
UINT_MAX = 2**64 - 1
CLAIM_HI = "0.4576"


def section(height, width, periodic):
    """List site weights in (y,z) order and each transverse edge once."""
    sites = []
    for y in range(width):
        side = not periodic and y in (0, width - 1)
        for z in range(height):
            top = z in (0, height - 1)
            monomer = 31 * top + (41 if top else 23) * side
            longitudinal = DEN + 17 * top + 21 * side
            outgoing = []
            if z + 1 < height:
                outgoing.append((1, DEN + 21 * side))
            if y + 1 < width:
                outgoing.append((height, DEN + 17 * top))
            if periodic and y == 0:
                outgoing.append((height * (width - 1), DEN + 17 * top))
            sites.append((monomer, longitudinal, outgoing))
    return sites


def multiply(sites, vector, scratch, temp, upward):
    """Bound one full transfer image by 2**exponent times the returned vector."""
    half = vector.size // 2
    exponent = 0
    for monomer, longitudinal, edges in reversed(sites):
        weight_sum = max(DEN, monomer + longitudinal + sum(w for _, w in edges))
        # All components entering this local step are at most 2**BITS.
        # Also allow addition of the ceiling bias, which never exceeds the raw maximum.
        if 2 * weight_sum * (1 << BITS) > UINT_MAX:
            raise ArithmeticError("local uint64 overflow guard")
        low = vector[:half]
        vacant = scratch[::2]
        np.multiply(low, monomer, out=vacant)
        np.multiply(vector[half:], longitudinal, out=temp)
        np.add(vacant, temp, out=vacant)
        for distance, weight in edges:
            stride = 1 << (distance - 1)
            dst = vacant.reshape(-1, 2, stride)[:, 0, :]
            src = low.reshape(-1, 2, stride)[:, 1, :]
            work = temp[:half // 2].reshape(src.shape)
            np.multiply(src, weight, out=work)
            np.add(dst, work, out=dst)
        np.multiply(low, DEN, out=scratch[1::2])
        peak = int(scratch.max())
        if peak == 0:
            raise ArithmeticError("zero transfer image")
        shift = max(0, peak.bit_length() - BITS)
        if upward and shift:
            np.add(scratch, (1 << shift) - 1, out=scratch)
        np.right_shift(scratch, shift, out=scratch)
        exponent += shift - 7
        vector, scratch = scratch, vector
    return vector, scratch, exponent


def compare(image, exponent, initial, bound, upward):
    """Check 2**exponent * image <= bound * initial or the reverse, exactly."""
    left, right = bound.denominator, bound.numerator
    if exponent >= 0:
        left <<= exponent
    else:
        right <<= -exponent
    common = gcd(left, right)
    left, right = left // common, right // common
    if max(left, right) >= 1 << 30:
        raise ArithmeticError("comparison limb overflow guard")
    if int(initial.min()) == 0:
        raise ArithmeticError("Collatz-Wielandt witness has a zero component")
    # Chunking bounds the memory used by the two exact products.
    block = 1 << 17
    for start in range(0, image.size, block):
        stop = start + block
        def product_limbs(x, factor):
            # The low multiplication fits in 62 bits. The carried high part
            # fits in 53-32+30+1 bits, since all vector entries are <=2**53.
            mask = (1 << 32) - 1
            low = (x & mask) * factor
            high = (x >> 32) * factor + (low >> 32)
            return high, low & mask

        ah, al = product_limbs(image[start:stop], left)
        bh, bl = product_limbs(initial[start:stop], right)
        if upward:
            failed = (ah > bh) | ((ah == bh) & (al > bl))
        else:
            failed = (ah < bh) | ((ah == bh) & (al < bl))
        if np.any(failed):
            return False
    return True


def certify(sites, bound, upward, label):
    size = 1 << len(sites)
    vector = np.full(size, 1 << (BITS - 1), dtype=np.uint64)
    scratch = np.empty_like(vector)
    work = np.empty(size // 2, dtype=np.uint64)
    initial = np.empty_like(vector)
    for iteration in range(1, 38):
        test = iteration >= 21 and iteration % 2 == 1
        if test:
            np.copyto(initial, vector)
        vector, scratch, exponent = multiply(sites, vector, scratch, work, upward)
        if test and compare(vector, exponent, initial, bound, upward):
            print(f"{label}: {bound} certified at step {iteration}", file=sys.stderr, flush=True)
            return bound
    raise ArithmeticError("radius bound not certified")


def direct_transfer_check(sites):
    # Independently enumerate all tilings of each uncovered subset.
    size = 1 << len(sites)
    v0 = np.array([3 + k*k for k in range(size)], dtype=np.uint64)
    from functools import cache

    @cache
    def layer(mask):
        if not mask:
            return Fraction(1)
        first = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << first)
        monomer, _, edges = sites[first]
        total = Fraction(monomer, DEN) * layer(rest)
        for distance, weight in edges:
            bit = 1 << (first + distance)
            if rest & bit:
                total += Fraction(weight, DEN) * layer(rest ^ bit)
        return total

    exact = []
    for occupied in range(size):
        expected = Fraction()
        for out in range(size):
            if occupied & out:
                continue
            term = layer((size - 1) ^ (occupied | out)) * int(v0[out])
            for k, (_, weight, _) in enumerate(sites):
                if out & (1 << k):
                    term *= Fraction(weight, DEN)
            expected += term
        exact.append(expected)
    for upward in (False, True):
        v = v0.copy()
        v, _, e = multiply(sites, v, np.empty_like(v), np.empty(size // 2, dtype=v.dtype), upward)
        for i, expected in enumerate(exact):
            actual = int(v[i]) * Fraction(2)**e
            if (actual < expected if upward else actual > expected):
                raise ArithmeticError("explicit matching sum disagrees with transfer")


def verify_lower():
    direct_transfer_check(section(2, 2, False))
    direct_transfer_check(section(2, 3, True))
    lower = certify(section(4, 6, False), Fraction(634055, 4), False, "open 4x6 lower")
    upper = certify(section(4, 4, False), Fraction(343913, 100), True, "open 4x4 upper")
    cylinder = certify(section(2, 12, True), Fraction(19692423, 100), True, "cyclic 2x12 upper")
    from math import floor, log
    estimate = log(float(lower / upper)) / 4 - log(float(cylinder)) / 24
    endpoint = f"{floor(estimate * 10**10 - 1) / 10**10:.10f}"
    x = 24 * Fraction(endpoint)
    term = total = Fraction(1)
    for k in range(1, 101):
        term *= x / k
        total += term
    # Bound the positive Taylor tail by its first term times a geometric sum.
    exp_upper = total + (term * x / 101) / (1 - x / 102)
    if not (0 < x < 102 and exp_upper < (lower / upper)**6 / cylinder):
        raise ArithmeticError("claimed logarithmic lower bound failed")
    return endpoint



"""Simple cubic perfect matchings: a 31-position helical transfer.

The maximum growth occurs in the middle sectors by alternating-path
exchange. Each sweep is a product of positive shears on one fixed weight.
The final six sweeps include an explicit binary32 outward error factor,
followed by integer comparisons and a rational exponential lower sum.
The README proves the reductions and details the arithmetic contract.
"""

import math
import time
import numpy as np


def slices(d, s):
    # Consecutive runs on which changing the bit is an order translation.
    assert d.size == s.size and d.size
    br = np.flatnonzero((np.diff(d) != 1) | (np.diff(s) != 1)) + 1
    for l, h in zip(np.r_[0, br], np.r_[br, len(d)]):
        yield slice(d[l], d[h - 1] + 1), slice(s[l], s[h - 1] + 1)


class Axis:
    """List all words on one parity by population and then by numerical value."""

    def __init__(self, order):
        self.bit = {i: 1 << (len(order) - 1 - r) for r, i in enumerate(order)}
        w = np.arange(1 << len(order), dtype=np.int32)
        pop = np.bitwise_count(w)
        self.words = [w[pop == k] for k in range(len(order) + 1)]

    def local(self, w, i, j, s):
        a, b = self.bit[i], self.bit[j]
        v = self.words[w]
        d = np.flatnonzero((v & (a + b)) == (a if s else b))
        r = np.flatnonzero((v & (a + b)) == (b if s else a))
        return d, r

    def change(self, w, i, s):
        b = self.bit[i]
        d = np.flatnonzero((self.words[w] & b) == b * s)
        r = np.flatnonzero((self.words[w + 1 - 2 * s] & b) == b * (1 - s))
        return tuple(slices(d, r))


class Sweep:
    """Multiply by H or its conjugate by bit complementation."""

    def __init__(self, c, gaps, k):
        assert c % 2 == 1 and all(g % 2 == 0 and 0 < g < c for g in gaps)
        self.c = c
        self.k = k
        h = max(gaps)
        low = list(range(h))
        high = list(range(c - 1, c - h - 1, -1))
        order = list(dict.fromkeys(low + high + list(range(c))))
        ax = [Axis([i for i in order if i % 2 == p]) for p in range(2)]
        self.shapes = {}
        self.loc = {}
        self.cross = []
        for w in range(k + 1):
            if w >= len(ax[0].words) or k - w >= len(ax[1].words):
                continue
            self.shapes[w] = (len(ax[0].words[w]), len(ax[1].words[k - w]))
            for u in (0, 1):
                self.loc[w, u] = [
                    ax[u].local((w, k - w)[u], i, i - g, u)
                    for i in reversed(range(c))
                    if i % 2 == u
                    for g in gaps
                    if i >= g
                ]
        for i in reversed(range(c)):
            for g in gaps:
                if i >= g:
                    continue
                j = i + c - g
                even, odd = (i, j) if i % 2 == 0 else (j, i)
                for w in self.shapes:
                    if w + 1 in self.shapes:
                        ds = ax[0].change(w, even, 0)
                        es = ax[1].change(k - w, odd, 1)
                        self.cross.append((w, ds, es))
        assert sum(r * s for r, s in self.shapes.values()) == math.comb(c, k)
        self.ax = ax

    def fresh(self, dt=np.float32):
        return {w: np.ones(shape, dtype=dt) for w, shape in self.shapes.items()}

    def apply(self, v, flip):
        # Within each parity, apply all the non-wrapping subtractions of
        # gaps 10 and 2. Stripes avoid a full extra transpose buffer.
        for w, x in v.items():
            for u in (0, 1):
                mat = x.T if u else x
                width = max(1, 786432 // mat.shape[0])
                for z in range(0, mat.shape[1], width):
                    stripe = mat[:, z : z + width]
                    a = stripe.copy()
                    batch = max(1, 131072 // a.shape[1])
                    for d, s in self.loc[w, u]:
                        if flip:
                            d, s = s, d
                        for j in range(0, len(d), batch):
                            a[d[j : j + batch]] += a[s[j : j + batch]]
                    stripe[:] = a
                    del a
        # The remaining gates touch opposite parities. Slices are paired
        # in increasing order of the words with the changed bit erased.
        for w, ds, es in self.cross:
            left, right = v[w], v[w + 1]
            for a, b in ds:
                for t, u in es:
                    if flip:
                        right[b, u] += left[a, t]
                    else:
                        left[a, t] += right[b, u]


from fractions import Fraction as F
import json
import sys

C = 31
GAPS = (10, 2)
K = 15
STEPS = 6 * C
BASE = 80 << 23
CHUNK = 1 << 17


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def blocks(x):
    v = x.reshape(-1)
    for a in range(0, v.size, CHUNK):
        yield v[a : a + CHUNK]


def quantize(v):
    # Keep an exact 16-bit code for each positive dyadic q_i.
    saved = {}
    for w, x in v.items():
        s = np.empty(x.shape, dtype=np.uint16)
        for word, r in zip(blocks(x.view(np.uint32)), blocks(s), strict=True):
            check(
                int(word.min()) >= BASE and int(word.max()) <= (127 << 23),
                "seed out of range",
            )
            code = (word - BASE + 4096) >> 13
            check(int(code.max()) < 1 << 16, "seed encoding")
            r[:] = code
            word[:] = BASE + (code << 13)
        saved[w] = s
    return saved


def exact_ratio(v, saved):
    # Find max ceil(y_i / (2^97 q_i)). Only integer arithmetic here.
    bound = n = 0
    for w, x in v.items():
        check(x.shape == saved[w].shape, "shape")
        for raw, code in zip(blocks(x.view(np.uint32)), blocks(saved[w]), strict=True):
            check(
                int(raw.min()) >= 1 << 23 and int(raw.max()) < 255 << 23,
                "non-normal output",
            )
            z = BASE + (code.astype(np.uint32) << 13)
            diff = (raw >> 23).astype(np.int32) - (z >> 23).astype(np.int32) - 97
            check(int(diff.min()) >= 0 and int(diff.max()) <= 39, "shift range")
            a = ((raw & 0x7FFFFF) | 0x800000).astype(np.uint64)
            b = ((z & 0x7FFFFF) | 0x800000).astype(np.uint64)
            numer = a << diff.astype(np.uint64)
            bound = max(bound, int(((numer + b - 1) // b).max()))
            n += raw.size
    check(n == math.comb(C, K), "row coverage")
    return n, bound


def exp_lower(x):
    term = total = F(1)
    for j in range(1, 211):
        term *= x / j
        total += term
    return total


def verify_upper():
    start = time.monotonic()
    f = np.finfo(np.float32)
    check(f.nmant == 23 and f.maxexp == 128 and f.minexp == -126, "binary32 required")
    check(np.float32(1).view(np.uint32) == 127 << 23, "binary32 encoding")
    np.seterr(all="raise")
    op = Sweep(C, GAPS, K)
    v = op.fresh()
    for it in range(26):
        op.apply(v, it % 2 == 0)
        scale = max(a.max() for a in v.values())
        for a in v.values():
            a /= scale
        if it % 4 == 1:
            print(
                "search",
                it + 1,
                round(time.monotonic() - start, 2),
                file=sys.stderr,
                flush=True,
            )
    saved = quantize(v)
    for it in range(6):
        op.apply(v, it % 2 == 0)
        print(
            "enclosure",
            it + 1,
            round(time.monotonic() - start, 2),
            file=sys.stderr,
            flush=True,
        )
    n, b = exact_ratio(v, saved)
    # Each of the 2*C shears in a sweep uses at most one rounded
    # nonnegative addition per output. Include a full ulp per shear.
    rho = (b << 97) * F(1 << 23, (1 << 23) - 1) ** (2 * STEPS)
    print(
        "rows",
        n,
        "dyadic factor",
        b,
        "diagnostic",
        math.log(float(rho)) / STEPS,
        file=sys.stderr,
        flush=True,
    )
    heuristic = math.log(float(rho)) / STEPS
    upper = f"{math.ceil(heuristic * 10**10 + 1) / 10**10:.10f}"
    check(rho <= exp_lower(STEPS * F(upper)), "upper comparison failed")
    # Schrijver's bound per vertex is (1/2) log(3125/1296).
    t = F(3125 - 1296, 3125 + 1296)
    lower = "0.4400758426"
    check(
        sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(20)) >= F(lower),
        "lower comparison",
    )
    return upper



if __name__ == "__main__":
    lower = verify_lower()
    upper = verify_upper()
    print(json.dumps({"interval": [lower, upper]}))
