#!/usr/bin/env python3
"""Certified upper bound for the critical density of the Gilbert disk model.

Claim verified here:  lambda_c <= LAMBDA0 = 3221/1000.

Method (proved in README.md): a sequential exploration of the Gilbert graph that is
compared with site percolation on the triangular lattice (critical probability 1/2,
Kesten).  The only thing the proof needs from this program is one integer K and one
inequality:

  * G is the grid of half-open squares [i/N,(i+1)/N) x [j/N,(j+1)/N), N = 3000.
  * A = (n,0), B = (n/2,k) (grid units) span a lattice L; its sites carry the
    triangular-lattice graph with the six neighbour vectors +-A, +-B, +-(B-A).
  * I is a finite set of grid squares (the "cell"), with (0,0) in I, such that the
    translates I + v, v in L, are pairwise disjoint.
  * For s in I and a neighbour vector w, count(s,w) is the number of squares t in I + w
    with (|t_i - s_i| + 1)^2 + (|t_j - s_j| + 1)^2 <= N^2; every point of such a t is at
    distance < 1 from every point of s.
  * K = min over s in I and the six w of count(s,w).
  * Inequality:  exp(LAMBDA0 * K / N^2) > 2.

Everything the bound depends on is integer arithmetic (NumPy int64 with stated ranges,
Python integers and Fractions).  No floating point is used anywhere in this file.
All failures raise; there is no assert.  The printed upper endpoint is LAMBDA0 itself.
"""
import math
import sys
from fractions import Fraction

import numpy as np

# ----------------------------------------------------------------------------- parameters
N = 3000                      # grid squares per unit length
LAT_N = 1590                  # A = (LAT_N, 0)            (lattice spacing 0.53)
LAT_K = 1377                  # B = (LAT_N // 2, LAT_K)   (1377/1590 = 0.86604 ~ sqrt(3)/2)
RHO2 = (97 * LAT_N) ** 2 // 30000   # squared radius (grid units) of the rounding disc
LAMBDA0 = Fraction(3221, 1000)  # the upper bound that is certified
LOWER = "0.7698"              # published lower bound (Kong and Yeh), cited, not verified here


def fail(msg):
    raise RuntimeError("CERTIFICATE FAILED: " + msg)


def neighbour_vectors(n, k):
    """The six neighbour vectors of the lattice spanned by A=(n,0), B=(n/2,k)."""
    if n % 2 != 0 or n <= 0 or k <= 0:
        fail("lattice parameters")
    h = n // 2
    vecs = ((n, 0), (-n, 0), (h, k), (-h, -k), (h - n, k), (n - h, -k))
    A, B = (n, 0), (h, k)
    expected = {A, (-A[0], -A[1]), B, (-B[0], -B[1]),
                (B[0] - A[0], B[1] - A[1]), (A[0] - B[0], A[1] - B[1])}
    if len(vecs) != 6 or set(vecs) != expected or len(expected) != 6:
        fail("neighbour vectors")
    return vecs


def build_cell(n, k, rho2):
    """Boolean array m and offset W: square (i, j) (lower-left corner (i, j) in grid units)
    belongs to the cell I iff m[j + W, i + W].  A square is taken when all four of its
    corners (x, y) satisfy x^2 + y^2 <= rho2 and 2|x*wx + y*wy| <= wx^2 + wy^2 for
    w in {A, B, B - A}.  (Any finite set would do for the proof; the properties the proof
    needs, disjoint translates and (0,0) in I, are checked separately.)"""
    h = n // 2
    W = n
    c = np.arange(-W, W + 1, dtype=np.int32)
    X, Y = np.meshgrid(c, c)                  # corner coordinates, |X|,|Y| <= n < 2^11 (int32)
    ok = (X * X + Y * Y) <= rho2
    for wx, wy in ((n, 0), (h, k), (h - n, k)):
        ok &= (2 * np.abs(X * wx + Y * wy)) <= (wx * wx + wy * wy)   # < 2^24, no overflow
    m = ok[:-1, :-1] & ok[1:, :-1] & ok[:-1, 1:] & ok[1:, 1:]
    return m, W


def cell_squares(m, W):
    """The cell as explicit Python integer pairs (i, j)."""
    js, is_ = np.nonzero(m)
    return [(int(i) - W, int(j) - W) for i, j in zip(is_, js)]


def check_disjoint_translates(ci, cj, n, k):
    """Raise unless the translates I + v (v in the lattice) are pairwise disjoint, i.e.
    unless no two squares of I differ by a lattice vector.  (i,j) and (i',j') differ by a
    lattice vector a*A + b*B iff j - j' = b*k and i - i' - b*(n/2) = a*n; so the pair
    ((i - q*(n/2)) mod n, j - q*k) with q = floor(j/k) is a complete invariant.
    ci, cj: int64 arrays of the square coordinates (|values| < 2^20)."""
    h = n // 2
    q = cj // k                                   # floor division (NumPy rounds down)
    r = cj - q * k                                # 0 <= r < k
    x = (ci - q * h) % n                          # 0 <= x < n
    if int(r.min()) < 0 or int(r.max()) >= k or int(x.min()) < 0 or int(x.max()) >= n:
        fail("residue range")
    key = x * k + r                               # injective on pairs (x, r); < n*k < 2^40
    key.sort()
    if bool(np.any(key[1:] == key[:-1])):
        fail("two squares of the cell differ by a lattice vector")


def reach(dj, N):
    """Largest c >= 0 with (c + 1)^2 + (|dj| + 1)^2 <= N^2, or -1 if there is none."""
    d = abs(dj) + 1
    if d > N:
        return -1
    return math.isqrt(N * N - d * d) - 1      # isqrt >= 0, so the result is >= -1


def min_count(m, N, n, k, spot=()):
    """K = min over squares s of the cell and over the six neighbour vectors w of
    count(s, w), computed with row prefix sums.  `spot` is a list of (row, col) positions
    (in the cropped array) whose counts are returned for an independent re-check."""
    js, is_ = np.nonzero(m)
    j0, i0 = int(js.min()), int(is_.min())
    mc = m[j0:int(js.max()) + 1, i0:int(is_.max()) + 1]
    R, C = mc.shape
    total = int(mc.sum())
    if total >= 2 ** 31 - 1:
        fail("int32 range")                       # all counts are <= total
    pad = n + N + 1
    # P[r, pad + 1 + x] = number of cell squares in row r with column <= x  (x in Z)
    P = np.zeros((R, C + 1 + 2 * pad), dtype=np.int32)
    P[:, pad + 1:pad + C + 1] = np.cumsum(mc, axis=1, dtype=np.int32)
    P[:, pad + C + 1:] = P[:, pad + C:pad + C + 1]
    best = None
    spot_counts = {}
    tmp = np.empty((R, C), dtype=np.int32)        # work buffer
    for (wi, wj) in neighbour_vectors(n, k):
        cnt = np.zeros((R, C), dtype=np.int32)
        for e in range(-(R - 1), R):          # target square row = source row + e, then + wj
            c = reach(e + wj, N)
            if c < 0:
                continue
            s0, s1 = max(0, -e), min(R, R - e)    # source rows having a target row
            if s0 >= s1:
                continue
            # target square (x + wi, row) with |x + wi - col| <= c  <=>  col-wi-c <= x <= col-wi+c
            hi = pad + 1 - wi + c                 # P index of "x <= col - wi + c" at col = 0
            lo = pad - wi - c                     # P index of "x <= col - wi - c - 1" at col = 0
            if lo < 0 or hi + C > P.shape[1]:
                fail("padding")
            np.subtract(P[s0 + e:s1 + e, hi:hi + C], P[s0 + e:s1 + e, lo:lo + C], out=tmp[:s1 - s0])
            cnt[s0:s1] += tmp[:s1 - s0]
        worst = int(cnt[mc].min())
        if best is None or worst < best:
            best = worst
        for (r, col) in spot:
            spot_counts[(r, col, wi, wj)] = int(cnt[r, col])
    return best, total, spot_counts, (j0, i0)


def count_direct(squares_set_list, s, w, N):
    """count(s, w) straight from the definition, in Python integers."""
    (si, sj), (wi, wj) = s, w
    NN = N * N
    c = 0
    for (ti, tj) in squares_set_list:
        a = abs(ti + wi - si) + 1
        b = abs(tj + wj - sj) + 1
        if a * a + b * b <= NN:
            c += 1
    return c


def self_test():
    """Compare min_count with the definition, for every source square, on small instances
    (including irregular cells and cells much larger than the connection range)."""
    if exp_exceeds_two(Fraction(6931, 10000)) or not exp_exceeds_two(Fraction(6932, 10000)):
        fail("self-test: exp")                    # ln 2 = 0.693147...
    cases = [(24, 12, 10, 60), (30, 16, 14, 80), (40, 22, 19, 150), (17, 12, 10, 60),
             (60, 32, 28, 300), (9, 12, 10, 45)]
    for (Nt, n, k, rho2) in cases:
        m, W = build_cell(n, k, rho2)
        # make the cell irregular (deterministically) to exercise the general code path
        m = m.copy()
        m[::3, ::5] = False
        sq = cell_squares(m, W)
        if not sq:
            fail("self-test cell empty")
        # the disjointness test must accept this cell and reject it once a translate of
        # one of its squares is added
        ci = np.array([a for a, b in sq], dtype=np.int64)
        cj = np.array([b for a, b in sq], dtype=np.int64)
        check_disjoint_translates(ci, cj, n, k)
        keys = set()
        for (i, j) in sq:                          # same invariant with Python integers
            q = j // k
            keys.add(((i - q * (n // 2)) % n, j - q * k))
        if len(keys) != len(sq):
            fail("self-test: disjointness (Python integers)")
        try:
            check_disjoint_translates(np.append(ci, ci[0] + n // 2 - n), np.append(cj, cj[0] + k), n, k)
        except RuntimeError:
            pass
        else:
            fail("self-test: overlapping translate not detected")
        js, is_ = np.nonzero(m)
        j0, i0 = int(js.min()), int(is_.min())
        spots = [(j + W - j0, i + W - i0) for (i, j) in sq]
        best, total, sc, off = min_count(m, Nt, n, k, spot=spots)
        if total != len(sq) or off != (j0, i0):
            fail("self-test bookkeeping")
        ref_best = None
        for w in neighbour_vectors(n, k):
            for (i, j) in sq:
                ref = count_direct(sq, (i, j), w, Nt)
                if sc[(j + W - j0, i + W - i0, w[0], w[1])] != ref:
                    fail("self-test: count mismatch")
                if ref_best is None or ref < ref_best:
                    ref_best = ref
        if ref_best != best:
            fail("self-test: minimum mismatch")


def exp_exceeds_two(t):
    """True only if exp(t) > 2, for a Fraction t > 0: every Taylor partial sum of exp at
    t > 0 is a strict lower bound of exp(t)."""
    if t <= 0:
        return False
    term = Fraction(1)
    s = Fraction(1)
    for j in range(1, 25):
        term = term * t / j
        s += term
    return s > 2


def main():
    self_test()

    n, k = LAT_N, LAT_K
    m, W = build_cell(n, k, RHO2)
    if not bool(m[W, W]):                          # square (0, 0) = [0,1/N) x [0,1/N)
        fail("the square containing the origin is not in the cell")
    js, is_ = np.nonzero(m)
    ti = is_.astype(np.int64) - W                  # square coordinates (i, j) of the cell
    tj = js.astype(np.int64) - W
    check_disjoint_translates(ti, tj, n, k)

    # deterministic sample of source squares for the independent re-check
    j0, i0 = int(js.min()), int(is_.min())
    step = max(1, len(ti) // 40)
    idx = list(range(0, len(ti), step)) + [len(ti) - 1]
    sample = [(int(ti[q]), int(tj[q])) for q in idx]
    spots = [(j + W - j0, i + W - i0) for (i, j) in sample]

    K, total, sc, off = min_count(m, N, n, k, spot=spots)
    if total != len(ti) or off != (j0, i0):
        fail("bookkeeping")

    # independent re-check of the sampled counts, straight from the definition (int64)
    for w in neighbour_vectors(n, k):
        for (i, j) in sample:
            a = np.abs(ti + w[0] - i) + 1          # < 2^13
            b = np.abs(tj + w[1] - j) + 1
            ref = int(np.count_nonzero(a * a + b * b <= N * N))
            got = sc[(j + W - j0, i + W - i0, w[0], w[1])]
            if got != ref:
                fail("sampled count mismatch")
            if ref < K:
                fail("sampled count below the reported minimum")

    if K <= 0:
        fail("K must be positive")
    t = LAMBDA0 * K / (N * N)
    if not exp_exceeds_two(t):
        fail("exp(lambda0*K/N^2) > 2 not verified")

    print("grid N = %d, lattice A = (%d, 0), B = (%d, %d), rho^2 = %d" % (N, n, n // 2, k, RHO2))
    print("cell: %d squares, area %d/%d" % (total, total, N * N))
    print("K = %d  (minimum sure-reach count over all source squares and 6 directions)" % K)
    print("exp(lambda0*K/N^2) > 2 verified exactly for lambda0 = %s" % LAMBDA0)
    print('{"interval": ["%s", "%d/%d"]}' % (LOWER, LAMBDA0.numerator, LAMBDA0.denominator))


if __name__ == "__main__":
    main()
    sys.stdout.flush()
