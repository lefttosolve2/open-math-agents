"""Certified upper bound for Klarner's constant (growth constant of fixed polyominoes).

Problem: https://lefttosolve.com/physics/p/klarner-constant-polyomino-growth
Quantity: lambda = lim_{n -> infinity} A(n)^(1/n), A(n) = number of fixed polyominoes.
Claimed enclosure: [400253/100000, 452352/100000] = [4.00253, 4.52352].

Method (Bui, arXiv:2511.00461v2, Section 4 = Lemma 4 + Theorem 2):
  * Lemma 4 lists 17 convolution inequalities between counting sequences
    C, D, E, F, G, H, P, Q, R, S, T, U, V, W, X, Y, Z.  Each sequence counts
    polyominoes of a certain neighbourhood type; A(n) <= G(n).
  * Theorem 2 replaces the inequalities by equalities, assumes the generating
    functions (a_n) -> sum a_n zeta^n exist, and evaluates them at zeta = 1/beta.
    If some positive rationals c, ..., z satisfy the resulting 17 algebraic
    inequalities at zeta, then every sequence grows at most like beta^n, hence
    A(n) <= G(n) <= g * beta^n and lambda <= beta.
  * This program *builds* such a certificate for beta = 452352/100000 and
    verifies every inequality in exact rational arithmetic (fractions.Fraction,
    no floating point anywhere).  The certificate is a supersolution of the
    monotone map F_zeta below, found by iterating F_zeta from 0 on the grid of
    multiples of 1/10^6; the iteration stops only at a point v with F_zeta(v) <= v,
    which is exactly the certificate condition.
  * The lower end 4.00253 is the refereed lower bound of Barequet, Rote and
    Shalah (ESA 2015 / Commun. ACM 59(7) 2016), used for the other end as the
    problem statement allows.

Everything is exact: integers and Fractions only, so there is no rounding error
to account for; see README.md for the proof of the certificate step.
"""
import json
from fractions import Fraction as F

NAMES = ['c', 'd', 'e', 'f', 'g', 'h', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z']


def F_map(v, zeta):
    """The map of Bui's Theorem 2: one application replaces the left side of each of
    the 17 inequalities by its right side (Lemma 4 evaluated at zeta = 1/beta).

    A point v with F_map(v, zeta) <= v (componentwise, v > 0) is a certificate that
    the growth rate of every sequence of Lemma 4 is at most 1/zeta.
    """
    z2 = zeta * zeta
    c, d, e, f, g, h = v['c'], v['d'], v['e'], v['f'], v['g'], v['h']
    p, q, r = v['p'], v['q'], v['r']
    s, t, u = v['s'], v['t'], v['u']
    vv, w = v['v'], v['w']
    x, y, z = v['x'], v['y'], v['z']
    out = {}
    out['c'] = zeta + zeta * e
    out['d'] = zeta + zeta * g
    out['e'] = zeta + zeta * f
    out['q'] = zeta * g + zeta * (g * e) + z2 * (u + t * g + r * u)
    out['s'] = zeta * g + zeta * e * e + z2 * t + z2 * x * g + z2 * y * u
    out['v'] = zeta * s + z2 * (g * g + t * e + r * t)
    out['w'] = zeta * s + z2 * (e * g + x * e + y * t)
    out['x'] = zeta * d + z2 * (g + u)
    out['y'] = zeta * c + z2 * (g + t)
    out['z'] = zeta * c + z2 * (e + x)
    out['p'] = e * h + q * d + x * r + vv * y + u * y * z
    out['u'] = d * h + s * d + y * r + w * y + u * z * z
    out['g'] = out['e'] + out['q']
    out['f'] = out['g'] + out['p']
    out['h'] = out['d'] + out['s']
    out['t'] = out['x'] + out['v']
    out['r'] = out['y'] + out['w']
    return out


def ceil_grid(x, den):
    """Smallest multiple of 1/den that is >= x, for a Fraction x >= 0."""
    scaled = -((-x.numerator * den) // x.denominator)  # exact ceil(x * den)
    return F(scaled, den)


def build_certificate(beta, zeta, den=10 ** 6, max_iter=200000):
    """Exact grid iteration v <- ceil_den(F_map(v)) from 0.

    The map is monotone, so the sequence is nondecreasing on the grid; it stops at
    the first v with F_map(v) <= v, which is a valid certificate.  Returns
    (v, iterations) or (None, -1) if the bound is out of reach.
    """
    v = {k: F(0) for k in NAMES}
    for it in range(max_iter):
        nv = F_map(v, zeta)
        if all(nv[k] <= v[k] for k in NAMES):
            return v, it
        nv = {k: ceil_grid(nv[k], den) for k in NAMES}
        if max(nv.values()) > 10 ** 7:  # diverging: zeta is above the threshold
            return None, -1
        v = nv
    return None, -1


def verify_certificate(v, zeta):
    """Exact check of the 17 certificate inequalities; returns dict of slacks."""
    nv = F_map(v, zeta)
    slacks = {k: v[k] - nv[k] for k in NAMES}
    assert all(s >= 0 for s in slacks.values()), "certificate inequality violated"
    assert all(v[k] > 0 for k in NAMES), "certificate must be positive"
    return slacks


def integer_sequences(N):
    """The sequences of Lemma 4 with inequalities replaced by equalities, computed in
    exact integer arithmetic from the initial values C(1)=...=H(1)=1, P(1)=...=Z(1)=0.
    Convention: a sequence at index <= 0 is 0.  This is the sanity check: it must be
    dominated by the certificate times beta^n."""
    def g0(seq, n):
        return seq[n] if n >= 1 else 0

    S = {k: [0] * (N + 1) for k in NAMES}
    for k in ['c', 'd', 'e', 'f', 'g', 'h']:
        S[k][1] = 1
    for n in range(2, N + 1):
        S['c'][n] = g0(S['e'], n - 1)
        S['d'][n] = g0(S['g'], n - 1)
        S['e'][n] = g0(S['f'], n - 1)
        S['q'][n] = (g0(S['g'], n - 1)
                     + sum(g0(S['g'], i) * g0(S['e'], n - 1 - i) for i in range(1, n - 1))
                     + g0(S['u'], n - 2)
                     + sum(g0(S['t'], i) * g0(S['g'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['r'], i) * g0(S['u'], n - 2 - i) for i in range(1, n - 2)))
        S['s'][n] = (g0(S['g'], n - 1)
                     + sum(g0(S['e'], i) * g0(S['e'], n - 1 - i) for i in range(1, n - 1))
                     + g0(S['t'], n - 2)
                     + sum(g0(S['x'], i) * g0(S['g'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['y'], i) * g0(S['u'], n - 2 - i) for i in range(1, n - 2)))
        S['v'][n] = (g0(S['s'], n - 1)
                     + sum(g0(S['g'], i) * g0(S['g'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['t'], i) * g0(S['e'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['r'], i) * g0(S['t'], n - 2 - i) for i in range(1, n - 2)))
        S['w'][n] = (g0(S['s'], n - 1)
                     + sum(g0(S['e'], i) * g0(S['g'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['x'], i) * g0(S['e'], n - 2 - i) for i in range(1, n - 2))
                     + sum(g0(S['y'], i) * g0(S['t'], n - 2 - i) for i in range(1, n - 2)))
        S['x'][n] = g0(S['d'], n - 1) + g0(S['g'], n - 2) + g0(S['u'], n - 2)
        S['y'][n] = g0(S['c'], n - 1) + g0(S['g'], n - 2) + g0(S['t'], n - 2)
        S['z'][n] = g0(S['c'], n - 1) + g0(S['e'], n - 2) + g0(S['x'], n - 2)
        S['p'][n] = (sum(g0(S['e'], i) * g0(S['h'], n - i) for i in range(1, n))
                     + sum(g0(S['q'], i) * g0(S['d'], n - i) for i in range(1, n))
                     + sum(g0(S['x'], i) * g0(S['r'], n - i) for i in range(1, n))
                     + sum(g0(S['v'], i) * g0(S['y'], n - i) for i in range(1, n))
                     + sum(g0(S['u'], i) * g0(S['y'], j) * g0(S['z'], n - i - j)
                           for i in range(1, n) for j in range(1, n - i)))
        S['u'][n] = (sum(g0(S['d'], i) * g0(S['h'], n - i) for i in range(1, n))
                     + sum(g0(S['s'], i) * g0(S['d'], n - i) for i in range(1, n))
                     + sum(g0(S['y'], i) * g0(S['r'], n - i) for i in range(1, n))
                     + sum(g0(S['w'], i) * g0(S['y'], n - i) for i in range(1, n))
                     + sum(g0(S['u'], i) * g0(S['z'], j) * g0(S['z'], n - i - j)
                           for i in range(1, n) for j in range(1, n - i)))
        S['g'][n] = S['e'][n] + S['q'][n]
        S['f'][n] = S['g'][n] + S['p'][n]
        S['h'][n] = S['d'][n] + S['s'][n]
        S['t'][n] = S['x'][n] + S['v'][n]
        S['r'][n] = S['y'][n] + S['w'][n]
    return S


def enclosure():
    beta = F(452352, 100000)          # 4.52352, the claimed upper bound
    zeta = 1 / beta
    lo = F(400253, 100000)            # 4.00253: refereed lower bound (Barequet, Rote, Shalah)

    v, iterations = build_certificate(beta, zeta)
    if v is None:
        raise RuntimeError("no certificate at beta = %s" % beta)
    slacks = verify_certificate(v, zeta)

    # Sanity check, exact integers: the sequences of Lemma 4 are dominated by the
    # certificate times beta^n for the first 30 values.
    N = 30
    S = integer_sequences(N)
    for k in NAMES:
        for n in range(1, N + 1):
            assert F(S[k][n]) <= v[k] * beta ** n, ("bound violated", k, n)
    assert beta > lo

    print("beta          =", beta, "=", float(beta))
    print("zeta = 1/beta =", zeta)
    print("certificate iterations:", iterations)
    print("min slack of the 17 inequalities:", min(slacks.values()),
          "=", float(min(slacks.values())))
    print("certificate c..z:")
    for k in NAMES:
        print("   %s = %s" % (k, v[k]))
    print("G(30) =", S['g'][N], " <= g*beta^30:", F(S['g'][N]) <= v['g'] * beta ** N,
          " (G(30)^(1/30) ~", round(S['g'][N] ** (1.0 / N), 6), ", informational only)")
    return lo, beta


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
