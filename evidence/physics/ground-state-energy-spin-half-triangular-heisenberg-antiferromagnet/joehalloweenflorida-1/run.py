"""Certified enclosure for ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet
(https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet).

Lower end (the new part): an exact decomposition H_L = sum over all translates of one 16-site cluster operator
    h = sum_{i<j in C} w_ij S_i.S_j ,
with exact dyadic weights w_ij such that, for every displacement class, the weights sum to 1 (nearest neighbours)
or to 0 (all other displacements). Then E_0(L) >= L^2 lambda_min(h), so e_0 >= lambda_min(h). The lower bound on
lambda_min(h) is certified by a floating-point Cholesky factorisation of h - lambda I on the two spin-flip blocks
of the S^z = 0 sector, with a rigorous a posteriori bound on the residual (README.md).
Upper end: the exactly evaluated energy per site of a product, over a tiling by 4x4 rhombi, of a spin-flip
symmetric S^z = 0 integer vector on the open rhombus (inter-cluster bonds contribute exactly 0).
Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
import gc
import json
import sys
from fractions import Fraction
from itertools import combinations

import numpy as np

# --- the lattice: sites (x, y) in Z^2, nearest-neighbour displacements (1,0), (0,1), (1,-1) ----------------------
NN = {(1, 0), (0, 1), (1, -1)}


def disp_class(p, q):
    d = (q[0] - p[0], q[1] - p[1])
    return d if d > (0, 0) else (-d[0], -d[1])


# --- the lower-bound certificate --------------------------------------------------------------------------------
C = [(-2, 0), (-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)]
DEN = 2 ** 20
WNUM = [
    22919, 23002, 101153, 25368, 4511, 25100, 22247, 3383, 2579, 4794, 3534, -8505,
    0, 2537, 0, 20701, 113013, 44179, 3050, 9690, -3089, -9980, 4186, 4018,
    -2231, -4550, 3945, 0, -2537, 112337, 9301, 4230, 43364, -6362, -2255, 0,
    3331, -10033, -5074, -2579, 4869, 4560, 137735, -9675, 137618, 180168, -63850, 2932,
    -8124, -61138, -18532, -2495, 4193, -3853, 43554, 4510, 140541, 138191, 24330, -4300,
    -17901, 5938, 8670, -8344, -6756, -4948, -6133, 112926, 23198, -2386, -2812, 9788,
    20674, 0, 4326, 139691, -18141, -8323, 43485, 136736, 5669, -5188, 25733, 7628,
    180364, 21348, -4993, 178681, 136967, -8764, 20925, -16549, 101696, -2054, -66177, 135821,
    112037, 2876, -14378, 0, 3011, 25572, 23291, 2386, 4236, 111811, 9776, 4093,
    23418, 20559, 133469, -12609, 100774, 109165, 41925, 24508, 39424, 3991, 2012, 23075,
]           # WNUM[k] / DEN is the weight of the k-th pair of combinations(range(16), 2)

U = Fraction(1, 2 ** 53)  # unit roundoff of binary64


def gamma(k):
    return k * U / (1 - k * U)


def check_decomposition():
    n = len(C)
    assert len(set(C)) == n
    pairs = list(combinations(range(n), 2))
    assert len(WNUM) == len(pairs)
    sums = {}
    for (i, j), a in zip(pairs, WNUM):
        d = disp_class(C[i], C[j])
        sums[d] = sums.get(d, Fraction(0)) + Fraction(a, DEN)
    for d, s in sums.items():
        assert s == (1 if d in NN else 0), (d, s)
    assert all(d in sums for d in NN)
    return [(p, a) for p, a in zip(pairs, WNUM) if a != 0]


def flip_blocks(n, terms):
    """Integer matrices 4*DEN*h on the flip-even and flip-odd halves of the S^z = 0 sector.
    Basis: (|s> +- |~s>)/sqrt2 for s < ~s. With 4 S_i.S_j = sz_i sz_j (+-1) + 2 (flip of an antiparallel pair)."""
    st = np.array([s for s in range(1 << n) if bin(s).count("1") == n // 2], dtype=np.int64)
    full = (1 << n) - 1
    reps = st[st < (st ^ full)]
    R = len(reps)
    pos = -np.ones(1 << n, dtype=np.int64)
    pos[reps] = np.arange(R)
    for sign in (1, -1):
        M = np.zeros((R, R), dtype=np.int64)
        for (i, j), a in terms:
            d = ((reps >> i) ^ (reps >> j)) & 1
            M[np.arange(R), np.arange(R)] += np.where(d == 0, a, -a)
            m = np.nonzero(d)[0]
            t = reps[m] ^ ((1 << i) | (1 << j))
            tp = pos[t]
            isrep = tp >= 0
            tq = np.where(isrep, tp, pos[t ^ full])
            np.add.at(M, (m, tq), np.where(isrep, 2 * a, 2 * a * sign))
        assert np.array_equal(M, M.T)
        yield M


def psd_slack(Mint):
    """A Fraction -E with lambda_min(Mint) >= -E, for an integer symmetric matrix Mint (README.md, 'Rounding')."""
    n = Mint.shape[0]
    assert int(np.abs(Mint).max()) < 2 ** 52              # every entry is an exact double
    M = Mint.astype(np.float64)
    L = np.linalg.cholesky(M)                             # any real L: M = L L^T + E, so M >= -||E||_inf
    assert np.all(np.isfinite(L))
    P = L @ L.T
    np.subtract(M, P, out=P)
    np.abs(P, out=P)
    del M
    gc.collect()
    r = float(P.sum(axis=1).max())
    del P
    gc.collect()
    np.abs(L, out=L)
    Q = L @ L.T
    q = float(Q.sum(axis=1).max())
    del Q, L
    gc.collect()
    g = gamma(n)
    rr = Fraction(r) / (1 - g) / (1 - U)                  # row sums of |M - fl(L L^T)|
    qq = Fraction(q) / (1 - g) / (1 - g)                  # row sums of |L| |L|^T
    return -(rr + g * qq)                                 # |fl(LL^T) - LL^T| <= gamma_n |L||L|^T


def lower_bound():
    terms = check_decomposition()
    n = len(C)
    lam = Fraction(-618518, DEN)                       # trial value, below lambda_min(h)
    shift = lam * 4 * DEN
    assert shift.denominator == 1
    best = None
    for M in flip_blocks(n, terms):
        M[np.arange(len(M)), np.arange(len(M))] -= int(shift)
        s = psd_slack(M)
        del M
        gc.collect()
        best = s if best is None else min(best, s)
    # lambda_min(4 DEN h) >= 4 DEN lam + best on both blocks, i.e. on the whole S^z = 0 sector
    lo = lam + best / (4 * DEN)
    print(f"lower bound: lambda_min(h) >= {float(lo):.9f} (slack {float(best):.3e})", file=sys.stderr)
    return lo


# --- the upper bound: product of rhombus states -----------------------------------------------------------------
RH = [(x, y) for y in range(4) for x in range(4)]          # 4x4 rhombus; its translates by 4Z^2 tile the lattice


def rhombus_energy():
    n = len(RH)
    E = [(i, j) for i, j in combinations(range(n), 2) if disp_class(RH[i], RH[j]) in NN]
    assert len(E) == 33
    st = np.array([s for s in range(1 << n) if bin(s).count("1") == n // 2], dtype=np.int64)
    idx = -np.ones(1 << n, dtype=np.int64)
    idx[st] = np.arange(len(st))
    flip = idx[st ^ ((1 << n) - 1)]

    def matvec(v):
        w = np.zeros_like(v)
        for i, j in E:
            d = ((st >> i) ^ (st >> j)) & 1
            w += np.where(d == 0, 0.25, -0.25) * v
            m = np.nonzero(d)[0]
            w[idx[st[m] ^ ((1 << i) | (1 << j))]] += 0.5 * v[m]
        return w
    # untrusted: a few hundred steps of shifted power iteration give a good trial vector
    rng = np.random.default_rng(1)
    v = rng.standard_normal(len(st))
    for _ in range(600):
        v = 8.0 * v - matvec(v)
        v = 0.5 * (v + v[flip])
        v /= np.linalg.norm(v)
    q = np.rint(v / np.abs(v).max() * 2 ** 20).astype(np.int64)
    assert np.array_equal(q, q[flip])
    num4 = 0
    for i, j in E:                                        # exact <q|4H|q>, sums below 2^40 * 12870 < 2^63
        d = ((st >> i) ^ (st >> j)) & 1
        num4 += int(np.sum((1 - 2 * d) * q * q))
        m = np.nonzero(d)[0]
        num4 += 2 * int(np.sum(q[m] * q[idx[st[m] ^ ((1 << i) | (1 << j))]]))
    den4 = 4 * int(np.sum(q * q))
    e = Fraction(num4, den4) / n
    print(f"upper bound: rhombus product state {float(e):.9f} per site", file=sys.stderr)
    return e


def dec(q, digits, up):
    s = 10 ** digits
    k = -((-q.numerator * s) // q.denominator) if up else (q.numerator * s) // q.denominator
    sign = "-" if k < 0 else ""
    t = str(abs(k)).rjust(digits + 1, "0")
    return f"{sign}{t[:-digits]}.{t[-digits:]}"


lo = lower_bound()
hi = rhombus_energy()
assert lo <= hi
print(json.dumps({"interval": [dec(lo, 6, False), dec(hi, 6, True)]}))
