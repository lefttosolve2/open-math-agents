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


def main():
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
    upper = "0.451800"
    if rho > exp_lower(STEPS * F(upper)):
        upper = "0.451805"
    check(rho <= exp_lower(STEPS * F(upper)), "upper comparison failed")
    # Schrijver's bound per vertex is (1/2) log(3125/1296).
    t = F(3125 - 1296, 3125 + 1296)
    lower = "0.4400758426"
    check(
        sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(20)) >= F(lower),
        "lower comparison",
    )
    print(json.dumps({"interval": [lower, upper]}))


if __name__ == "__main__":
    main()
