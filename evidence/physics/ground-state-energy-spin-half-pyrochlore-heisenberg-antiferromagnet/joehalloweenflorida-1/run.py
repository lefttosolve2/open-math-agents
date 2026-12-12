"""Certified enclosure for ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet
(https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet).

Upper end: the exactly evaluated energy per site of an explicit product state. The pyrochlore lattice is tiled by
the translates, under a lattice LAMBDA, of two 24-site clusters C0 and C1. Each cluster is a chain of four hexagons
of a hard-hexagon covering. On each cluster we put an explicit vector psi_a with integer amplitudes, in the S^z = 0
sector and exactly symmetric under the global spin flip, so <S_i> = 0 for every site. Bonds between clusters then
contribute <S_i>.<S_j> = 0, and the energy per site of the product state is
    (<psi_0|H_C0|psi_0>/<psi_0|psi_0> + <psi_1|H_C1|psi_1>/<psi_1|psi_1>) / 48,
which run.py evaluates in exact integer/rational arithmetic. The vectors come from a floating-point Lanczos
run; they only affect how good the bound is, never whether it holds.
Lower end: the elementary bound -3/4 of the statement. Argument and checks: README.md.
Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
import json
import sys
from fractions import Fraction
from itertools import product

import numpy as np

# --- geometry, in coordinates scaled by 4 (so that every coordinate is an integer) -------------------------------
# Pyrochlore sites: R + b with R in the fcc lattice F = {v in (2Z)^3 : (v1+v2+v3)/2 even} and b one of B below.
# Nearest neighbours are at squared distance 2.
B = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
LAMBDA = [(0, 4, 4), (6, 0, 6), (6, 4, 2)]            # the supercell lattice (a sublattice of F)
C0 = [(0, 0, 0), (0, 1, 1), (-1, 2, 1), (-2, 2, 0), (-2, 1, -1), (-1, 0, -1), (1, 0, 1), (1, 1, 0), (2, 2, 0),
      (3, 2, 1), (3, 1, 2), (2, 0, 2), (2, 3, 1), (3, 3, 0), (3, 4, -1), (2, 5, -1), (1, 5, 0), (1, 4, 1), (4, 4, 0),
      (5, 5, 0), (6, 5, -1), (6, 4, -2), (5, 3, -2), (4, 3, -1)]
C1 = [(4, 6, -2), (5, 7, -2), (6, 7, -3), (6, 6, -4), (5, 5, -4), (4, 5, -3), (6, 6, 0), (6, 7, 1), (5, 8, 1),
      (4, 8, 0), (4, 7, -1), (5, 6, -1), (7, 6, 1), (7, 7, 0), (8, 7, -1), (9, 6, -1), (9, 5, 0), (8, 5, 1), (7, 2, 1),
      (7, 3, 0), (8, 4, 0), (9, 4, 1), (9, 3, 2), (8, 2, 2)]


def in_F(v):
    return all(c % 2 == 0 for c in v) and (sum(v) // 2) % 2 == 0


def is_site(p):
    return sum(in_F(tuple(p[k] - b[k] for k in range(3))) for b in B) == 1


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def reduce_mod_lambda(p):
    """Canonical representative of p + LAMBDA (exact: solve with Fractions and take fractional parts)."""
    M = [[Fraction(LAMBDA[c][r]) for c in range(3)] for r in range(3)]       # columns = lattice vectors
    D = det3(M)
    # Cramer's rule: coefficients x with M x = p
    x = []
    for c in range(3):
        Mc = [[(Fraction(p[r]) if cc == c else M[r][cc]) for cc in range(3)] for r in range(3)]
        x.append(det3(Mc) / D)
    f = [xi - (xi.numerator // xi.denominator) for xi in x]                  # fractional parts in [0,1)
    return tuple(f)


def check_tiling():
    assert all(in_F(v) for v in LAMBDA)
    index = abs(det3(LAMBDA)) // 16                     # [F : LAMBDA]; det of a basis of F is 16
    assert abs(det3(LAMBDA)) % 16 == 0
    sites = C0 + C1
    assert all(is_site(p) for p in sites), "every cluster point is a pyrochlore site"
    reps = {reduce_mod_lambda(p) for p in sites}
    assert len(reps) == len(sites) == 4 * index, "C0 and C1 contain exactly one site of each class mod LAMBDA"
    # every pyrochlore site has 6 nearest neighbours (sanity check of the coordinates)
    for p in sites:
        nn = [q for q in product(*[range(c - 1, c + 2) for c in p])
              if sum((q[k] - p[k]) ** 2 for k in range(3)) == 2 and is_site(q)]
        assert len(nn) == 6
    return index


def bonds(C):
    return [(i, j) for i in range(len(C)) for j in range(i + 1, len(C))
            if sum((C[i][k] - C[j][k]) ** 2 for k in range(3)) == 2]


# --- the cluster Hamiltonian H_C = sum over bonds S_i.S_j on the S^z = 0 sector ---------------------------------
class Sector:
    def __init__(self, n, E):
        self.n, self.E = n, E
        allst = np.arange(1 << n, dtype=np.int64)
        pc = np.zeros(1 << n, dtype=np.int8)
        for k in range(n):
            pc += ((allst >> k) & 1).astype(np.int8)
        self.st = np.nonzero(pc == n // 2)[0].astype(np.int64)
        del allst, pc
        self.idx = np.zeros(1 << n, dtype=np.int32)
        self.idx[self.st] = np.arange(len(self.st), dtype=np.int32)
        self.flip = self.idx[self.st ^ ((1 << n) - 1)]                    # index of the spin-flipped state

    def matvec(self, v):                                                    # floating point, for Lanczos only
        w = np.zeros_like(v)
        for i, j in self.E:
            d = ((self.st >> i) ^ (self.st >> j)) & 1
            w += np.where(d == 0, 0.25, -0.25) * v
            m = np.nonzero(d)[0]
            w[self.idx[self.st[m] ^ ((1 << i) | (1 << j))]] += 0.5 * v[m]
        return w

    def exact_energy(self, q):
        """<q|H|q>/<q|q> as an exact Fraction for an integer vector q (int64, |q| < 2^19)."""
        assert q.dtype == np.int64 and int(np.abs(q).max()) < 2 ** 19
        num4 = 0                                         # <q|4H|q>, an integer
        CH = 1 << 20
        for i, j in self.E:
            d = ((self.st >> i) ^ (self.st >> j)) & 1
            sgn = 1 - 2 * d                              # +1 aligned (4 Sz Sz = +1), -1 anti-aligned
            m = np.nonzero(d)[0]
            t = self.idx[self.st[m] ^ ((1 << i) | (1 << j))]
            for a in range(0, len(q), CH):               # chunk sums stay below 2^38 * 2^20 < 2^63
                num4 += int(np.sum(sgn[a:a + CH] * q[a:a + CH] * q[a:a + CH]))
            for a in range(0, len(m), CH):               # 4 * (1/2)(S+S- + S-S+) contributes 2 q_s q_t
                num4 += 2 * int(np.sum(q[m[a:a + CH]] * q[t[a:a + CH]]))
        den4 = 4 * sum(int(np.sum(q[a:a + CH] * q[a:a + CH])) for a in range(0, len(q), CH))
        return Fraction(num4, den4)


def lanczos_vector(S, steps=70):
    """Approximate ground vector in the spin-flip-even subspace (two-pass Lanczos, three vectors in memory)."""
    def sym(v):
        return 0.5 * (v + v[S.flip])
    rng = np.random.default_rng(12345)
    v0 = sym(rng.standard_normal(len(S.st)))
    v0 /= np.linalg.norm(v0)

    def run(coef=None):
        a, b = [], []
        v_prev, v = np.zeros_like(v0), v0.copy()
        out = coef[0] * v if coef is not None else None
        beta = 0.0
        for k in range(steps):
            w = sym(S.matvec(v)) - beta * v_prev
            al = float(w @ v)
            w -= al * v
            beta = float(np.linalg.norm(w))
            a.append(al); b.append(beta)
            v_prev, v = v, w / beta
            if coef is not None and k + 1 < len(coef):
                out += coef[k + 1] * v
        return a, b, out
    a, b, _ = run()
    T = np.diag(a) + np.diag(b[:-1], 1) + np.diag(b[:-1], -1)
    ev, U = np.linalg.eigh(T)
    _, _, x = run(U[:, 0])
    return sym(x), ev[0]


def integer_vector(S, x):
    """Integer vector, exactly in the S^z = 0 sector (by construction) and exactly spin-flip symmetric."""
    x = 0.5 * (x + x[S.flip])                            # exactly symmetric: a + b == b + a in floating point
    q = np.rint(x / np.abs(x).max() * (2 ** 18)).astype(np.int64)
    assert np.array_equal(q, q[S.flip])
    return q


def enclosure():
    index = check_tiling()
    n_sites = 4 * index                                  # sites per translate of C0 u C1
    total = Fraction(0)
    for C in (C0, C1):
        E = bonds(C)
        S = Sector(len(C), E)
        x, ritz = lanczos_vector(S)
        q = integer_vector(S, x)
        e = S.exact_energy(q)
        print(f"cluster: {len(C)} sites, {len(E)} bonds, Lanczos {ritz:.8f}, exact Rayleigh quotient {float(e):.8f}",
              file=sys.stderr)
        total += e
        del S
    upper = total / n_sites
    print(f"upper bound {float(upper):.8f} per site", file=sys.stderr)
    return Fraction(-3, 4), upper


def dec_up(q, digits=7):
    s = 10 ** digits
    n = -((-q.numerator * s) // q.denominator)           # ceil(q * 10^digits)
    sign = "-" if n < 0 else ""
    t = str(abs(n)).rjust(digits + 1, "0")
    return f"{sign}{t[:-digits]}.{t[-digits:]}"


lo, hi = enclosure()
print(json.dumps({"interval": ["-3/4", dec_up(hi)]}))
