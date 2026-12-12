#!/usr/bin/env python3
"""Exact rational variational certificate for the two-electron critical nuclear charge Z_c.

Proves Z_c <= 911029/1000000 = 0.911029 in 100% exact rational arithmetic
(Python stdlib fractions.Fraction, zero floating-point rounding error),
paired with Lieb's rigorous lower bound Z_c >= 1/2 (Lieb 1984, N < 2Z + 1).
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, factorial
import sys

Z_BOUND = Fraction(911029, 1000000)

# Six dyadic split-shell Hylleraas exponent pairs (alpha, beta, max_degree):
# phi_(al,be,i,j,k)(r1, r2, r12) = e^(-al*r1 - be*r2) r1^i r2^j r12^k + (r1 <-> r2)
SHELLS = (
    (Fraction(29, 32), Fraction(1, 256), 1),
    (Fraction(29, 32), Fraction(1, 64), 2),
    (Fraction(29, 32), Fraction(1, 16), 4),
    (Fraction(29, 32), Fraction(3, 16), 5),
    (Fraction(29, 32), Fraction(1, 2), 4),
    (Fraction(29, 32), Fraction(7, 8), 3),
)

# Exact integer coefficients c_u for the 160 basis functions ordered by SHELLS and (i, j, k).
COEFFS = (
    -453344, 1737, -1259, 293, 111450747, 669404,
    16885, -1418719, -36313, 20803, 152770, -2565,
    2065, -9905, -19860011807, 699999021, -6782759, 97067,
    -401, 324220617, -8909725, -19360, -229, -3269641,
    -5127, 406, 77673, 512, -775, 438435349,
    -4870186, -2278422, 21976, -7445317, 4566851, -31154,
    -2168818, -2982, 11751, 20486138, 1379708, -7518,
    -1854597, -1567, 12079, 812729, -27824, 15010,
    6368, -86701964829, -13228359554, 72756882, 126326, 103457,
    1990, 4264452777, 813554958, -4001243, -256646, -8714,
    930172474, -26064640, 235614, 9069, -54471118, 236030,
    4900, 1480603, -17706, -6098, -3420377363, -734345293,
    22270111, 1438569, -15828, 1348410911, 22581176, -7427220,
    -34617, -89571645, 8355318, 337762, -1240201, -476977,
    174861, 1476536414, -49402318, -306353, -11857, -101894321,
    5322495, 72410, 123048, -258024, 125944, -23675454,
    -1860787, -12833, 4049790, 140392, -193949, 442948,
    15233, -47222, 6117, 100000000000, 30588675632, 12113369381,
    126635175, -419409, 67841305935, -3169751693, -2018243225, -16530381,
    -1917036604, 1005099441, 104331483, 357618985, 8512222, 6426342,
    -13424302615, -6273390153, -663221639, -5421858, -8987658794, 1638884942,
    84648890, 1372472584, -95618123, -89483181, -3795626155, -194217542,
    -1307088, 1028293789, 54186304, -192399167, -119194606, 10451882,
    14149567, -7007771, -13824039456, -26737947881, -11202710853, -204482861,
    -11018162643, 976255576, -11385979783, -7666034291, -3845035815, -1738895341,
    -7786940842, 2990940670, 9114173393, 18362689225, 62685807, 15511161448,
    -3988307653, 5465287588, -12065755318, 492177290,
)


@lru_cache(maxsize=None)
def half_int(a: Fraction, b: Fraction, A: int, B: int) -> Fraction:
    """Exact integral over {r1 >= r2 >= 0} of exp(-a*r1 - b*r2) * r1^A * r2^B dr1 dr2."""
    ab = a + b
    total = Fraction(0)
    fa = factorial(A)
    for m in range(A + 1):
        coeff = Fraction(fa * factorial(A - m + B), factorial(A - m))
        total += coeff / ((a ** (m + 1)) * (ab ** (A - m + B + 1)))
    return total


@lru_cache(maxsize=None)
def J_int(a: Fraction, b: Fraction, p: int, q: int, r: int) -> Fraction:
    """Exact integral over r1>=0, r2>=0, |r1-r2|<=r12<=r1+r2 of exp(-a*r1 - b*r2) r1^p r2^q r12^r."""
    M = r + 1
    total = Fraction(0)
    for j in range(1, M + 1, 2):
        c = Fraction(2 * comb(M, j), M)
        total += c * (half_int(a, b, p + M - j, q + j) + half_int(b, a, q + M - j, p + j))
    return total


def build_basis():
    basis = []
    for al, be, om in SHELLS:
        for i in range(om + 1):
            for j in range(om + 1):
                for k in range(om + 1):
                    if i + j + k <= om:
                        basis.append((al, be, i, j, k))
    return basis


def verify_analytic_identities() -> None:
    """Self-check exact J_int normalization and textbook 1s^2 matrix elements."""
    s_1s = J_int(Fraction(2), Fraction(2), 1, 1, 1)
    assert s_1s == Fraction(1, 8), f"Unexpected 1s^2 overlap: {s_1s}"
    vee_1s = J_int(Fraction(2), Fraction(2), 1, 1, 0)
    assert vee_1s / s_1s == Fraction(5, 8), f"Unexpected <1s^2|1/r12|1s^2>: {vee_1s / s_1s}"
    vn_1s = J_int(Fraction(2), Fraction(2), 0, 1, 1) + J_int(Fraction(2), Fraction(2), 1, 0, 1)
    assert vn_1s / s_1s == Fraction(2), f"Unexpected <1s^2|1/r1+1/r2|1s^2>: {vn_1s / s_1s}"


def main() -> None:
    verify_analytic_identities()
    basis = build_basis()
    assert len(basis) == len(COEFFS), f"Basis/coeff mismatch: {len(basis)} vs {len(COEFFS)}"

    acc_S: dict[tuple[Fraction, Fraction, int, int, int], Fraction] = defaultdict(Fraction)
    acc_H: dict[tuple[Fraction, Fraction, int, int, int], Fraction] = defaultdict(Fraction)

    sh_half = ((Fraction(1, 2), 1, 1, 1),)
    sh_c1 = ((Fraction(1, 4), 2, 1, 0), (Fraction(1, 4), 0, 1, 2), (Fraction(-1, 4), 0, 3, 0))
    sh_c2 = ((Fraction(1, 4), 1, 2, 0), (Fraction(1, 4), 1, 0, 2), (Fraction(-1, 4), 3, 0, 0))
    sh_S = ((Fraction(1), 1, 1, 1),)
    sh_V = ((-Z_BOUND, 0, 1, 1), (-Z_BOUND, 1, 0, 1), (Fraction(1), 1, 1, 0))

    def d1(al: Fraction, i: int, j: int, k: int):
        res = [(-al, i, j, k)]
        if i > 0:
            res.append((Fraction(i), i - 1, j, k))
        return res

    def d2(be: Fraction, i: int, j: int, k: int):
        res = [(-be, i, j, k)]
        if j > 0:
            res.append((Fraction(j), i, j - 1, k))
        return res

    def d12(i: int, j: int, k: int):
        return [(Fraction(k), i, j, k - 1)] if k > 0 else []

    def accumulate_pair(w_uv: Fraction, a1: Fraction, b1: Fraction, i1: int, j1: int, k1: int,
                        a2: Fraction, b2: Fraction, i2: int, j2: int, k2: int) -> None:
        a = a1 + a2
        b = b1 + b2

        def acc(target, t1, t2, shifts, scale: Fraction) -> None:
            for c1, p1, q1, r1 in t1:
                for c2, p2, q2, r2 in t2:
                    base = scale * c1 * c2
                    P, Q, R = p1 + p2, q1 + q2, r1 + r2
                    for cs, dp, dq, dr in shifts:
                        target[(a, b, P + dp, Q + dq, R + dr)] += base * cs

        f = ((Fraction(1), i1, j1, k1),)
        g = ((Fraction(1), i2, j2, k2),)
        f1, f2, f12 = d1(a1, i1, j1, k1), d2(b1, i1, j1, k1), d12(i1, j1, k1)
        g1, g2, g12 = d1(a2, i2, j2, k2), d2(b2, i2, j2, k2), d12(i2, j2, k2)

        acc(acc_S, f, g, sh_S, w_uv)
        acc(acc_H, f, g, sh_V, w_uv)
        acc(acc_H, f1, g1, sh_half, w_uv)
        acc(acc_H, f2, g2, sh_half, w_uv)
        acc(acc_H, f12, g12, sh_half, 2 * w_uv)
        acc(acc_H, f1, g12, sh_c1, w_uv)
        acc(acc_H, f12, g1, sh_c1, w_uv)
        acc(acc_H, f2, g12, sh_c2, w_uv)
        acc(acc_H, f12, g2, sh_c2, w_uv)

    n = len(basis)
    for u in range(n):
        cu = COEFFS[u]
        if cu == 0:
            continue
        a1, b1, i1, j1, k1 = basis[u]
        for v in range(u, n):
            cv = COEFFS[v]
            if cv == 0:
                continue
            # Factor 2 for symmetrized <phi_u | O | phi_v> = 2(<u1|O|v1> + <u1|O|v2>),
            # doubled again for off-diagonal pairs u < v.
            w_uv = Fraction(cu * cv * (2 if u == v else 4))
            a2, b2, i2, j2, k2 = basis[v]
            accumulate_pair(w_uv, a1, b1, i1, j1, k1, a2, b2, i2, j2, k2)
            accumulate_pair(w_uv, a1, b1, i1, j1, k1, b2, a2, j2, i2, k2)

    S_tot = sum((coef * J_int(*key) for key, coef in acc_S.items() if coef), Fraction(0))
    H_tot = sum((coef * J_int(*key) for key, coef in acc_H.items() if coef), Fraction(0))

    assert S_tot > 0, "Trial wavefunction must have strictly positive L^2 norm"
    threshold = -(Z_BOUND * Z_BOUND) / 2
    excess = H_tot - threshold * S_tot
    assert excess < 0, f"Variational energy not strictly below -Z^2/2 (excess={float(excess):.3e})"

    E_approx = float(H_tot / S_tot)
    thr_approx = float(threshold)
    print(
        f"Exact rational certificate verified at Z = {Z_BOUND} ({float(Z_BOUND):.7f}): "
        f"E(psi) = {E_approx:.14f} < -Z^2/2 = {thr_approx:.14f} "
        f"(exact margin = {float(excess / S_tot):.3e})",
        file=sys.stderr,
    )
    print(json.dumps({"interval": ["1/2", f"{Z_BOUND.numerator}/{Z_BOUND.denominator}"]}))


if __name__ == "__main__":
    main()
