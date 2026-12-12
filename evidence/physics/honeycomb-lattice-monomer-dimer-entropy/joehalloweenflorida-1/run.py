"""Certified enclosure for honeycomb-lattice-monomer-dimer-entropy
(https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy).

h = lim ln M(m,n)/(mn) for the brick-wall graph H(m,n) of the statement.
The proof is in README.md. In short, with rho_free(R) and rho_cyl(R) the Perron roots of the two-column transfer
matrices of the free strip and of the cylinder with R rows (R even):

    lower:  h >= [ln rho_free(2p+4r) - ln rho_free(4r)] / (4p)       (here p = 3, r = 4: rows 22 and 16)
    upper:  h <= ln rho_cyl(2k) / (4k)                               (here 2k = 22)

Each Perron root is enclosed by the Collatz-Wielandt inequalities
    min_i (Ax)_i/x_i <= rho(A) <= max_i (Ax)_i/x_i        (A >= 0 entrywise, x > 0),
with (Ax)_i computed in floating point and an explicit rounding bound (README.md, "Rounding").
Logarithms of the resulting exact rationals are taken in mpmath at 60 digits with an explicit margin.
Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
import json
import sys
from fractions import Fraction

import mpmath
import numpy as np

# --- the column transfer matrices -------------------------------------------------------------------------
# Rows i = 1..R, columns j. A state is the set of vertices of a column matched by a horizontal edge to the next
# column, stored as R bits. Column j has the vertical edges (i,j)-(i+1,j) with i+j even (and, on the cylinder,
# the wrap edge (R,j)-(1,j) when R+j is even). These edges are pairwise disjoint, so the column transfer
#   T_j(s,t) = [s and t disjoint] * (number of matchings of column j's vertical edges avoiding s and t)
# is a Kronecker product of one 2x2 factor per unpaired vertex and one 4x4 factor per vertical edge.
S1 = np.array([[1.0, 1.0], [1.0, 0.0]])          # one vertex: in-bit a, out-bit b, allowed unless a = b = 1
P2 = np.kron(S1, S1)
P2[0, 0] = 2.0                                     # both ends free: the vertical edge is used or not


def column_blocks(R, j, cyl):
    """Factors of T_j: list of (vertex indices 0-based, matrix). Built from the edge rule of the statement."""
    edges = [(i, i + 1) for i in range(1, R) if (i + j) % 2 == 0]
    if cyl and (R + j) % 2 == 0:
        edges.append((R, 1))
    seen = [v for e in edges for v in e]
    assert len(seen) == len(set(seen)), "vertical edges of a column must be disjoint"
    blocks = [((a - 1, b - 1), P2) for a, b in edges]
    blocks += [((i - 1,), S1) for i in range(1, R + 1) if i not in seen]
    return blocks


def apply(v, R, blocks):
    """v -> T v for T the Kronecker product described by blocks (all factors symmetric)."""
    v = v.reshape((2,) * R)
    for idx, M in blocks:
        k = len(idx)
        v = np.moveaxis(v, idx, list(range(k)))
        shape = v.shape
        v = (M @ v.reshape(2 ** k, -1)).reshape(shape)
        v = np.moveaxis(v, list(range(k)), idx)
    return v.reshape(-1)


# --- exact sanity checks against the statement: M(1,2)=2, M(2,3)=18, M(2,5)=148, M(4,4)=2679 ----------------
def M_exact(m, n):
    S1o = np.array([[1, 1], [1, 0]], dtype=object)
    P2o = np.kron(S1o, S1o)
    P2o[0, 0] = 2
    v = np.zeros(2 ** m, dtype=object)
    v[0] = 1                                          # nothing enters column 1
    for j in range(1, n + 1):
        bl = [(idx, P2o if len(idx) == 2 else S1o) for idx, _ in column_blocks(m, j, False)]
        v = apply(v, m, bl)
    return v[0]                                       # nothing leaves column n


assert [M_exact(1, 2), M_exact(2, 3), M_exact(2, 5), M_exact(4, 4)] == [2, 18, 148, 2679]

# --- rigorous Perron-root enclosure --------------------------------------------------------------------------
U = Fraction(1, 2 ** 53)                              # unit roundoff of IEEE binary64, round to nearest


def gamma(n):
    return n * U / (1 - n * U)


def perron(R, cyl):
    """Exact rationals (lo, hi) with lo <= rho(T_odd T_even) <= hi for R rows, free strip or cylinder."""
    b_even, b_odd = column_blocks(R, 2, cyl), column_blocks(R, 1, cyl)
    L = len(b_even) + len(b_odd)                      # number of block multiplications in one application
    x = np.ones(2 ** R)
    for _ in range(300):                              # power iteration: only chooses x, proves nothing
        y = apply(apply(x, R, b_even), R, b_odd)
        r = y / x
        x = y / y.max()
        if r.max() - r.min() <= 1e-15 * r.max():
            break
    x = x.copy()
    y = apply(apply(x, R, b_even), R, b_odd)          # the computed A x that the bounds use
    xmin = float(x.min())
    assert xmin > 2.0 ** -1000 and np.all(np.isfinite(y)), "x must be positive and normal; y finite"
    r = y / x
    rmin, rmax = Fraction(float(r.min())), Fraction(float(r.max()))
    # computed y_i = (Ax)_i (1+d), |d| <= gamma(4L); computed r_i = y_i/x_i (1+e), |e| <= U (README.md)
    g = gamma(4 * L)
    lo = rmin / ((1 + U) * (1 + g))
    hi = rmax / ((1 - U) * (1 - g))
    return lo, hi


mpmath.mp.dps = 60
EPS_LOG = Fraction(1, 10 ** 50)                       # far above the error of a 60-digit logarithm


def ln_approx(q):
    """A binary rational within 10^-55 of ln q (60-digit evaluation; q is far from 1, so no cancellation)."""
    v = mpmath.log(mpmath.mpf(q.numerator) / q.denominator)
    return Fraction(int(v.man)) * Fraction(2) ** int(v.exp)


def ln_lo(q):
    return ln_approx(q) - EPS_LOG


def ln_hi(q):
    return ln_approx(q) + EPS_LOG


def enclosure():
    p, r, k2 = 3, 4, 22
    lo_big, _ = perron(2 * p + 4 * r, False)          # 22 rows
    _, hi_small = perron(4 * r, False)                # 16 rows
    _, hi_cyl = perron(k2, True)                      # cylinder of circumference 22
    lower = (ln_lo(lo_big) - ln_hi(hi_small)) / (4 * p)
    upper = ln_hi(hi_cyl) / (2 * k2)
    print(f"lower bound {float(lower):.16f}  upper bound {float(upper):.16f}", file=sys.stderr)
    return lower, upper


def outward(lo, hi, digits=16):
    """Decimal strings: lo rounded down, hi rounded up."""
    s = 10 ** digits
    a = Fraction((lo * s).__floor__(), s)
    b = Fraction(-((-hi * s).__floor__()), s)
    return format_dec(a, digits), format_dec(b, digits)


def format_dec(q, digits):
    n = q * 10 ** digits
    assert n.denominator == 1 and n >= 0
    t = str(n.numerator).rjust(digits + 1, "0")
    return t[:-digits] + "." + t[-digits:]


lo, hi = enclosure()
assert lo <= hi
a, b = outward(lo, hi)
print(json.dumps({"interval": [a, b]}))
