#!/usr/bin/env python3
"""Rigorous upper bound for the gap of the spin-2 Heisenberg chain.

Problem (https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap):
    H_L = sum_{i in Z/LZ} S_i . S_{i+1},   spin 2 (S_i^2 = 6),   J = 1,   periodic ring,
    E_0(L) < E_1(L) <= ...   the DISTINCT eigenvalues,   Delta(L) = E_1(L) - E_0(L),
    Delta = liminf_{L even -> infinity} Delta(L).
Claim of this program:  Delta in [0, B] with B certified below. Nothing is claimed below 0.

The argument (README.md spells it out):

1.  Delta is a liminf, so Delta <= Delta(8): one fixed ring bounds the limit.
2.  H_8 commutes with S^z_tot and with SU(2).  Every irreducible component of H_8 has integer
    total spin (a sum of eight integer spins), hence contains an S^z = 0 vector, so every
    distinct eigenvalue of H_8 already occurs in the S^z = 0 sector.  That sector's lowest
    eigenvalue is simple (Perron-Frobenius after the Marshall rotation below), so its two lowest
    eigenvalues are exactly E_0(8) < E_1(8).
3.  Integer matrix.  With w(sigma) = prod_i C(4, 2 + m_i) and D = diag(sqrt w), set
        A := D^-1 (2H) D.
    Its entries are integers: a bond move raises m_i (factor sqrt((2-m)(3+m))) and lowers m_j
    (factor sqrt((2+m)(3-m))), and the diagonal scaling contributes
    sqrt(w_{m+1}/w_m) = sqrt((2-m)/(3+m)) resp. sqrt(w_{m-1}/w_m) = sqrt((2+m)/(3-m)), so the
    product is (2-m_i)(2+m_j) resp. (2+m_i)(2-m_j); the diagonal is 2 m_i m_j.  The eigenvalues
    of A are 2*E, and its eigenvectors are x = a / sqrt(w) for a an eigenvector of 2H.
4.  Marshall rotation.  Omega(sigma) = (-1)^(sum_i i*m_i) flips the sign of every off-diagonal
    entry of A (a bond move changes sum_i i*m_i by an odd number), so A' = Omega A Omega has
    off-diagonal entries <= 0 and the same spectrum.  With c >= max_i A'_ii the matrix c I - A'
    is entrywise nonnegative, so Collatz-Wielandt gives, for ANY rational x > 0,
        min_i (A' x)_i / x_i  <=  lambda_min(A') = 2 E_0(8)
    <= max_i (A' x)_i / x_i.
5.  Second eigenvalue.  Courant-Fischer: lambda_2(2H) is the minimum over 2-dimensional
    subspaces W of the largest Rayleigh quotient on W.  For the explicit rational subspace
    spanned by a_i = D x_i (i = 1, 2) that quotient is the largest generalised eigenvalue of the
    2x2 integer pencil
        A_ij = x_i^T D^2 A' x_j = a_i^T (2H) a_j,      B_ij = x_i^T D^2 x_j = a_i^T a_j,
    so 2 E_1(8) <= lambda_max(pencil), enclosed from above by an exact rational.
6.  Hence  Delta <= (lambda_max(pencil) - min_i (A' x)_i / x_i) / 2  and the bound is rounded up.

The double-precision vectors below only PRODUCE trial vectors; every inequality behind the
printed bound is evaluated in exact integer / rational arithmetic.
"""
import json
import math
from itertools import product

L = 8                     # even ring length used for the bound
K_LANCZOS = 100           # Lanczos steps (trial vectors only)
SCALE_BITS = 40           # trial vectors are rounded to integers of this dynamic range
SQRT_BITS = 80            # precision of the rational upper bound for the square root
SITE_WEIGHT = [math.comb(4, 2 + m) for m in range(-2, 3)]   # m = -2 .. 2


# ----------------------------------------------------------------------------- matrix A
def build(L):
    """A[i][j] as a sparse row list, plus w and the Marshall signs; A = 2 D H D^-1."""
    states = [s for s in product(range(-2, 3), repeat=L) if sum(s) == 0]
    index = {s: i for i, s in enumerate(states)}
    n = len(states)
    w = [1] * n
    sign = [1] * n
    rows = [[] for _ in range(n)]
    for k, s in enumerate(states):
        ww, par = 1, 0
        for i, m in enumerate(s):
            ww *= SITE_WEIGHT[m + 2]
            par ^= (i * m) & 1
        w[k] = ww
        sign[k] = -1 if par else 1
        diag = 0
        for i in range(L):
            j = (i + 1) % L
            mi, mj = s[i], s[j]
            diag += 2 * mi * mj
            if mi < 2 and mj > -2:                 # S_i^+ S_j^-
                t = list(s)
                t[i] += 1
                t[j] -= 1
                rows[k].append((index[tuple(t)], (2 - mi) * (2 + mj)))
            if mi > -2 and mj < 2:                 # S_i^- S_j^+
                t = list(s)
                t[i] -= 1
                t[j] += 1
                rows[k].append((index[tuple(t)], (2 + mi) * (2 - mj)))
        rows[k].append((k, diag))
    return states, rows, w, sign


def matvec(rows, x):
    out = [0] * len(rows)
    for i, r in enumerate(rows):
        acc = 0
        for c, val in r:
            acc += val * x[c]
        out[i] = acc
    return out


def rotated_matvec(rows, sign, x):
    """A' x = Omega A Omega x."""
    y = matvec(rows, [sign[i] * x[i] for i in range(len(x))])
    return [sign[i] * y[i] for i in range(len(y))]


def symmetric_matvec(rows, sw, v):
    """A = D^-1 (2H) D, so (2H v)_i = sqrt(w_i) * sum_j A_ij v_j / sqrt(w_j). Symmetric: floats only."""
    out = [0.0] * len(rows)
    for i, r in enumerate(rows):
        acc = 0.0
        for c, val in r:
            acc += val * v[c] / sw[c]
        out[i] = acc * sw[i]
    return out


# ----------------------------------------------------------------------------- trial vectors
def lanczos(rows, sw, k, seed=7):
    """Plain 3-term Lanczos in double precision. No orthogonality is claimed or needed: the
    vectors only serve as trial vectors for the exact certificate below. Converged copies of the
    lowest eigenvalue reappear in the tridiagonal after loss of orthogonality; the caller takes the
    lowest two well-separated Ritz values, whose vectors approximate the two lowest states."""
    n = len(rows)
    x = seed
    v = []
    for _ in range(n):
        x = (1103515245 * x + 12345) % (2 ** 31)
        v.append(x / 2 ** 31 - 0.5)
    nr = math.sqrt(sum(t * t for t in v))
    v = [t / nr for t in v]
    Q, al, be = [v], [], []
    for _ in range(k):
        z = symmetric_matvec(rows, sw, Q[-1])
        a = sum(Q[-1][i] * z[i] for i in range(n))
        al.append(a)
        y = [z[i] - a * Q[-1][i] for i in range(n)]
        if len(Q) > 1:
            b = be[-1]
            y = [y[i] - b * Q[-2][i] for i in range(n)]
        nr = math.sqrt(sum(t * t for t in y))
        if nr < 1e-14:
            break
        be.append(nr)
        Q.append([t / nr for t in y])
    return al, be, Q


def tridiag_eigenvalues(al, be, count=2):
    """The 'count' lowest eigenvalues of the tridiagonal, by bisection on the Sturm sequence."""
    m = len(al)

    def below(x):
        c, d = 0, 1.0
        for i in range(m):
            d = al[i] - x - ((be[i - 1] ** 2) / d if i > 0 else 0.0)
            if d < 0:
                c += 1
        return c

    out = []
    for target in range(count):
        a, b = -1e3, 1e3
        for _ in range(200):
            mid = (a + b) / 2
            if below(mid) > target:
                b = mid
            else:
                a = mid
        out.append((a + b) / 2)
    return out


def tridiag_solve(al, be, shift, rhs):
    m = len(al)
    c = [0.0] * m
    d = [0.0] * m
    den = al[0] - shift
    c[0] = (be[0] if m > 1 else 0.0) / den
    d[0] = rhs[0] / den
    for i in range(1, m):
        den = (al[i] - shift) - (be[i - 1] if i > 0 else 0.0) * c[i - 1]
        c[i] = (be[i] if i + 1 < m else 0.0) / den
        d[i] = (rhs[i] - (be[i - 1] if i > 0 else 0.0) * d[i - 1]) / den
    y = [0.0] * m
    y[m - 1] = d[m - 1]
    for i in range(m - 2, -1, -1):
        y[i] = d[i] - c[i] * y[i + 1]
    return y


def ritz_vector(al, be, Q, n, theta):
    """Inverse iteration on the tridiagonal, then back to the full space (floats)."""
    m = len(al)
    y = [1.0 / (i + 1) for i in range(m)]
    for _ in range(100):
        y = tridiag_solve(al, be, theta, y)
        nr = math.sqrt(sum(t * t for t in y))
        y = [t / nr for t in y]
    z = [0.0] * n
    for j in range(m):
        c = y[j]
        qj = Q[j]
        for i in range(n):
            z[i] += c * qj[i]
    return z


# ----------------------------------------------------------------------------- exact certificate
def to_integers(vec):
    """Positive integer vector proportional to |vec| with a dynamic range of 2^SCALE_BITS."""
    small = min(abs(t) for t in vec if t != 0.0)
    scale = (1 << SCALE_BITS) / small
    return [max(1, int(round(abs(t) * scale))) for t in vec]


def to_integers_signed(vec):
    small = min(abs(t) for t in vec if t != 0.0)
    scale = (1 << SCALE_BITS) / small
    return [int(round(t * scale)) for t in vec]


def collatz_wielandt(rows, sign, x):
    """min_i (A' x)_i / x_i for an integer x > 0, as a pair (num, den)."""
    y = rotated_matvec(rows, sign, x)
    best_n, best_d = None, None
    for i, xi in enumerate(x):
        yi = y[i]
        if best_n is None or yi * best_d < best_n * xi:
            best_n, best_d = yi, xi
    return best_n, best_d


def sqrt_upper(frac_value, bits=SQRT_BITS):
    """A rational r with r >= sqrt(frac_value) (frac_value >= 0, as a (num, den) pair of ints)."""
    num, den = frac_value
    if num <= 0:
        return 0, 1
    r = math.isqrt((num << (2 * bits)) // den) + 2
    return r, 1 << bits


def second_eigenvalue_upper(rows, w, sign, x1, x2):
    """Upper bound for lambda_2 of A' (= 2 E_1), from the 2x2 integer pencil."""
    y1 = rotated_matvec(rows, sign, x1)
    y2 = rotated_matvec(rows, sign, x2)
    a11 = sum(w[t] * x1[t] * y1[t] for t in range(len(w)))
    a12 = sum(w[t] * x1[t] * y2[t] for t in range(len(w)))
    a22 = sum(w[t] * x2[t] * y2[t] for t in range(len(w)))
    b11 = sum(w[t] * x1[t] * x1[t] for t in range(len(w)))
    b12 = sum(w[t] * x1[t] * x2[t] for t in range(len(w)))
    b22 = sum(w[t] * x2[t] * x2[t] for t in range(len(w)))
    # det(A - lambda B) = 0 with symmetric 2x2 A, B:  p lambda^2 - q lambda + r
    p = b11 * b22 - b12 * b12
    q = a11 * b22 + a22 * b11 - 2 * a12 * b12
    r = a11 * a22 - a12 * a12
    disc = q * q - 4 * p * r
    if p <= 0 or disc < 0:
        raise SystemExit('the trial subspace is degenerate')
    s_num, s_den = sqrt_upper((disc, 1))
    # (q + sqrt(disc)) / (2p), one exact rational
    lam_num = (q * s_den + s_num) * 1
    lam_den = 2 * p * s_den
    return lam_num, lam_den


def ceil_decimal(num, den, digits=10):
    """ceil(num/den * 10^digits) / 10^digits, exactly."""
    unit = 10 ** digits
    scaled = -((-num * unit) // den)          # ceil division, num may be negative
    return scaled, unit


def certify(L, k_lanczos=K_LANCZOS):
    """The certified bounds for one ring; floats only pick the trial vectors."""
    states, rows, w, sign = build(L)
    n = len(states)
    sw = [math.sqrt(t) for t in w]
    al, be, Q = lanczos(rows, sw, min(k_lanczos, n))
    lowest = tridiag_eigenvalues(al, be, min(8, len(al)))
    ritz0 = lowest[0]
    ritz1 = next(t for t in lowest[1:] if t > ritz0 + 1e-2)
    vec = [ritz_vector(al, be, Q, n, ritz0), ritz_vector(al, be, Q, n, ritz1)]
    ritz = [ritz0, ritz1]
    x0 = to_integers([sign[i] * vec[0][i] / sw[i] for i in range(n)])
    x2 = to_integers_signed([sign[i] * vec[1][i] / sw[i] for i in range(n)])
    lo_num, lo_den = collatz_wielandt(rows, sign, x0)
    hi_num, hi_den = second_eigenvalue_upper(rows, w, sign, x0, x2)
    num = hi_num * lo_den - lo_num * hi_den
    den = 2 * hi_den * lo_den
    return {'dim': n, 'ritz': ritz, 'e0': (lo_num, lo_den), 'e1': (hi_num, hi_den), 'delta': (num, den)}


def self_test():
    """Two rings whose spectrum is known exactly, to validate the weights, the rotation, the
    Collatz-Wielandt step and the pencil: L = 2 gives E = S(S+1) - 12, S = 0..4, so 2E0 = -24,
    2E1 = -20 and Delta(2) = 2; L = 4 gives Delta(4) = 1 exactly (checked here as a bound)."""
    r2 = certify(2, 40)
    e0 = r2['e0'][0] / r2['e0'][1]
    e1 = r2['e1'][0] / r2['e1'][1]
    assert abs(e0 - (-24.0)) < 1e-6, e0
    assert abs(e1 - (-20.0)) < 1e-6, e1
    r4 = certify(4, 60)
    d4 = r4['delta'][0] / r4['delta'][1]
    assert 0.999 < d4 < 1.001, d4
    return [('L=2', e0, e1), ('L=4', r4['e0'][0] / r4['e0'][1], r4['e1'][0] / r4['e1'][1])]


def decimal(num, den, digits=10):
    """num/den rounded up to `digits` decimals, as a string (exact integer arithmetic)."""
    unit = 10 ** digits
    scaled = -((-num * unit) // den)
    return '%d.%0*d' % (scaled // unit, digits, scaled % unit)


def main():
    for name, lo, hi in self_test():
        print('self test %s: 2E0 >= %.6f, 2E1 <= %.6f' % (name, lo, hi))
    res = certify(L)
    print('ring L = %d, S^z = 0 block dimension %d' % (L, res['dim']))
    print('lowest Ritz values of 2H  : %.10f %.10f' % tuple(res['ritz']))
    print('2 E_0 >= (Collatz-Wielandt): %.10f' % (res['e0'][0] / res['e0'][1]))
    print('2 E_1 <= (2x2 min-max)     : %.10f' % (res['e1'][0] / res['e1'][1]))
    upper = decimal(res['delta'][0], res['delta'][1], 10)
    print('Delta = liminf Delta(L) <= Delta(%d) <= %s' % (L, upper))
    print(json.dumps({'interval': ['0', upper]}))


if __name__ == '__main__':
    main()
