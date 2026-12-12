"""Cubic ice Ic: an exact rational enclosure of the configuration constant.

The upper certificate uses a 31-bond helical cut with a ternary state.
Float32 powers only propose candidates. The exhaustive inequality is checked
on integer vectors. The separate lower calculation uses rational weights.
See README.md for the graph reductions and arithmetic bounds.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction
import math
import sys
import time
import numpy as np


def C(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


BLOCK = 1 << 17


def maps(h, scratch):
    """Fixed-weight bit reversal plus the final-bit partition of each list.
    Use only the lower half of the weights. Complement reverses the order.
    The work arrays reuse space that later holds the power vector.
    """
    assert h % 2 == 1 and h < 31
    size = 1 << h
    rank = scratch[:size].view(np.uint32)
    weight = scratch[size : size + size // 4].view(np.uint8)
    rank[0] = weight[0] = 0
    for j in range(h):
        half = 1 << j
        extra = np.array([C(j, k + 1) for k in range(j + 1)], dtype=np.uint32)
        for b in range(0, half, BLOCK):
            r = min(half, b + BLOCK)
            weight[half + b : half + r] = weight[b:r] + np.uint8(1)
            rank[half + b : half + r] = rank[b:r] + extra[weight[b:r]]
    low = (h + 1) // 2
    tab = np.array(
        [int(format(i, "0%db" % low)[::-1], 2) for i in range(1 << low)], dtype=np.uint32
    )
    starts = [0]
    for k in range(low):
        starts.append(starts[-1] + C(h, k))
    assert starts[-1] == size // 2
    offsets = np.array(starts, dtype=np.uint32)
    rev = np.empty(size // 2, dtype=np.uint32)
    parity = np.empty(size // 2, dtype=np.uint8)
    for b in range(0, size, BLOCK):
        r = min(b + BLOCK, size)
        m = weight[b:r]
        keep = m < low
        indices = offsets[m[keep]] + rank[b:r][keep]
        a = np.arange(b, r, dtype=np.uint32)[keep]
        ar = (tab[a & ((1 << low) - 1)] << (h - low)) | (tab[a >> low] >> (2 * low - h))
        rev[indices] = rank[ar]
        parity[indices] = a & 1
    return [
        (rev[starts[k] : starts[k + 1]], parity[starts[k] : starts[k + 1]]) for k in range(low)
    ]


def rules(a):
    # State (i,z,long); the next long queue removes y and appends Y.
    # The first queue is a bits, the middle pair has total z.
    A = 1 << a
    rt = {}
    for i in range(A):
        x = i >> (a - 1)
        for z in range(3):
            for y in range(2):
                edges = []
                for e in range(2):
                    for Y in range(2):
                        X = y + z - Y - e
                        if 0 <= z - Y <= 1 and 0 <= X <= 1:
                            edges.append(((2 * i) % A + X, x + e, Y))
                rt[i, z, y] = edges
    return rt


def layout(a, h, k, t):
    # Each block uses lex order on the t-bit prefix and reverse-string
    # lex order on the remaining h-t bits, both at fixed weight.
    out = {}
    offset = 0
    for i in range(1 << a):
        for z in range(3):
            m = k - i.bit_count() - z
            for p in range(max(0, m - (h - t)), min(m, t) + 1):
                q = m - p
                nr, nc = C(t, p), C(h - t, q)
                out[i, z, p] = (offset, nr, nc)
                offset += nr * nc
    return out, offset


def view(buf, block):
    pos, rows, cols = block
    return buf[pos : pos + rows * cols].reshape(rows, cols)


def plan(a, h, k, rt):
    """Rectangle copies from suffix starts Y to prefix starts y, with no sparse matrix."""
    layouts = [layout(a, h, k, t) for t in range(h + 1)]
    n = layouts[0][1]
    assert all(m == n for d, m in layouts)
    plans = []
    for t in range(h):
        old = layouts[t][0]
        ops = []
        coverage = 0
        for (i, z, p1), db in layouts[t + 1][0].items():
            q = k - i.bit_count() - z - p1
            for y in (0, 1):
                p = p1 - y
                nr = C(t, p)
                if nr == 0:
                    continue
                start = C(t, p1) if y else 0
                dest = (db[0] + start * db[2], nr, db[2])
                src = []
                for j, Z, Y in rt[i, z, y]:
                    sb = old[j, Z, p]
                    left = C(h - t - 1, q + 1) if Y else 0
                    assert sb[1] == nr and left + db[2] <= sb[2]
                    src.append((sb, left))
                assert 1 <= len(src) <= 3
                ops.append((dest, src))
                coverage += nr * db[2]
        assert coverage == n
        plans.append(ops)
    return n, layouts[0][0], plans


def apply_step(v, w, ops):
    for dst, src in ops:
        target = view(w, dst)
        width = dst[2]
        b, j = src[0]
        x = view(v, b)[:, j : j + width]
        if len(src) == 1:
            target[:] = x
        else:
            b, j = src[1]
            np.add(x, view(v, b)[:, j : j + width], out=target)
            if len(src) == 3:
                b, j = src[2]
                target += view(v, b)[:, j : j + width]


def reverse_end(v, w, lay, k, perms):
    # The last layout has a fully forward prefix. Restart with a
    # fully reversed suffix. The outer (i,z) blocks are in the same order.
    for (i, z, _), (pos, _, n) in lay.items():
        m = k - i.bit_count() - z
        comp = m >= len(perms)
        r = perms[2 * len(perms) - 1 - m if comp else m][0]
        assert n == len(r)
        s = v[pos : pos + n]
        d = w[pos : pos + n]
        if comp:
            s, d = s[::-1], d[::-1]
        for b in range(0, n, BLOCK):
            d[b : b + BLOCK] = s[r[b : b + BLOCK]]


def to_integer(v):
    largest = float(v.max())
    if not 0 < float(v.min()) <= largest < math.inf:
        raise ArithmeticError("invalid candidate")
    # Each row has at most three terms. All later sums fit in uint32.
    limit = (2**32 - 1) // 3
    q = v.view(np.uint32)
    for b in range(0, len(v), BLOCK):
        a = np.rint(v[b : b + BLOCK].astype(np.float64) * (limit / largest))
        q[b : b + BLOCK] = np.clip(a, 1, limit).astype(np.uint32)
    return q


def compare_exact(q, s, plans, lay, k, perms, h, a, numer, denom):
    # Rows in q are in suffix-reversed order. In s they are in layout 1,
    # grouped first by the physical front bit y and then by reversed tail.
    if not (1 <= int(q.min()) and 3 * int(q.max()) < (1 << 32)):
        raise ArithmeticError("witness out of range")
    assert 0 < denom < (1 << 32) and 0 < numer < (1 << 32)
    # A snapshot is essential. The product stays fixed throughout this sweep.
    apply_step(q, s, plans[0])
    one, _ = layout(a, h, k, 1)
    seen = 0
    failed = 0
    for (i, z, _), (pos, _, n) in lay.items():
        m = k - i.bit_count() - z
        comp = m >= len(perms)
        parity = perms[h - m if comp else m][1]
        assert len(parity) == n
        if comp:
            parity = parity[::-1]
        u = q[pos : pos + n]
        for y in (0, 1):
            if (i, z, y) not in one:
                continue
            dest = view(s, one[i, z, y]).ravel()
            start = 0
            for b in range(0, n, BLOCK):
                idx = np.flatnonzero(parity[b : b + BLOCK] == (y ^ int(comp))) + b
                end = start + len(idx)
                if end > start:
                    dv = dest[start:end].astype(np.uint64)
                    vv = u[idx].astype(np.uint64)
                    bad = dv * np.uint64(denom) > vv * np.uint64(numer)
                    if np.any(bad):
                        failed += int(bad.sum())
                        fixes = (
                            dv[bad] * np.uint64(denom) + np.uint64(numer - 1)
                        ) // np.uint64(numer)
                        if 3 * int(fixes.max()) >= 1 << 32:
                            raise ArithmeticError("repaired entry out of range")
                        u[idx[bad]] = fixes.astype(np.uint32)
                start = end
            assert start == len(dest)
            seen += start
    assert seen == len(q)
    # A repaired vector must pass a fresh entire sweep before it can be used.
    return failed


def upper():
    """Verify Tq <= (22814773 / 10000000) q in one sector from each reversal pair."""
    a, h = 4, 25
    rt = rules(a)
    nmax = sum(C(a + h, 15 - z) for z in range(3))
    assert nmax == 222981435
    left = np.empty(nmax, np.float32)
    right = np.empty_like(left)
    perms = maps(h, left)
    checked = 0
    start = time.monotonic()
    num, den = 22814773, 10000000
    for k in range(15, -1, -1):
        n, lay, plans = plan(a, h, k, rt)
        assert n == sum(C(a + h, k - z) for z in range(3))
        v, w = left[:n], right[:n]
        v.fill(1)
        cycles = {15: 12, 14: 6, 13: 5, 12: 4, 0: 0}.get(k, 3)
        for _ in range(cycles):
            for ops in plans:
                apply_step(v, w, ops)
                v, w = w, v
            reverse_end(v, w, lay, k, perms)
            v, w = w, v
            v *= np.float32(1.0 / float(v.max()))
        q = to_integer(v)
        for step in range(48):
            count = compare_exact(q, w.view(np.uint32), plans, lay, k, perms, h, a, num, den)
            print(
                "sector",
                k,
                "size",
                n,
                "round",
                step,
                "violations",
                count,
                "elapsed",
                round(time.monotonic() - start, 2),
                file=sys.stderr,
                flush=True,
            )
            if count == 0:
                break
        else:
            raise ArithmeticError("integer inequality failed")
        checked += n
    assert checked == 3 * (1 << 28)
    assert 1510456**2 * den >= num * 10**12
    return "1.510456"


def lower():
    # Diamond graph: a vertex is an integer 4-tuple of sum 0 or 1.
    # Rooted directed closed trails split into two edge-disjoint halves.
    origin = (0, 0, 0, 0)
    vid, eid, graph = {}, {}, {}

    def vertex(x):
        if x not in vid:
            vid[x] = 1 << len(vid)
        return vid[x]

    def neighbours(x):
        if x not in graph:
            a = []
            for j in range(4):
                t = list(x)
                t[j] += 1 - 2 * sum(x)
                y = tuple(t)
                edge = (x, y) if sum(x) == 0 else (y, x)
                if edge not in eid:
                    eid[edge] = 1 << len(eid)
                a.append((y, vertex(y), eid[edge]))
            graph[x] = a
        return graph[x]

    def half(first, r):
        buckets = defaultdict(list)

        def walk(x, e, v, t):
            if t == 0:
                buckets[x].append((e, v))
                return
            for y, w, f in neighbours(x):
                if not (e & f):
                    walk(y, e | f, v | w, t - 1)

        x, w, f = neighbours(origin)[first]
        walk(x, f, vertex(origin) | w, r - 1)
        return buckets

    activity = Fraction(0)
    length_sum = Fraction(0)
    square_sum = Fraction(0)
    for r in range(2, 12):
        left, right = half(0, r), half(1, r)
        counts = Counter()
        for x, ls in left.items():
            rs = right.get(x, ())
            for e, v in ls:
                for f, w in rs:
                    if not (e & f):
                        counts[(v | w).bit_count()] += 1
        weight = sum((Fraction(12 * c, 4 * r * 3**m) for m, c in counts.items()), Fraction(0))
        activity += weight
        length_sum += 2 * r * weight
        square_sum += sum(
            (Fraction(12 * c, 4 * r * 9**m) for m, c in counts.items()), Fraction(0)
        )
    x = activity - length_sum**2 / 6 - square_sum / 2
    assert x > 0
    return Fraction(3, 2) * (1 + x + x * x / 2 + x**3 / 6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    hi = upper()
    lo = "1.5064002"
    if lower() < Fraction(lo):
        raise ArithmeticError("lower certificate failed")
    print(json.dumps({"interval": [lo, hi]}))
