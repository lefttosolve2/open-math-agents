#!/usr/bin/env python3
"""Certified rational enclosure for the monomer-dimer entropy h_hc of the
honeycomb lattice (per site, natural logarithm, monomer and dimer activities = 1).

Method (Friedland & Peled, 2005):
Let Z_tor(2k, 2n) be the matching partition function of the periodic 2k x 2n
brick-wall honeycomb torus. Because horizontal 2-row slices are reflection-
symmetric across the horizontal midline, the 2-row transfer matrix Q_{2n} = U U^T
is positive semidefinite, so Z_tor(2k, 2n) = Tr(Q_{2n}^k) = sum_i mu_i^k with mu_i >= 0.
By the power-mean and Cauchy-Schwarz inequalities, for every integer p >= 2:

    (ln Lambda(2p) - ln Lambda(2p - 2)) / 2  <=  h_hc  <=  ln Lambda(2p) / (2p),

where Lambda(m) = rho(A_even @ R) is the Perron-Frobenius eigenvalue of the
one-column honeycomb cylinder transfer matrix of even circumference m.

Here we certify Lambda(14) and Lambda(16) by exact arbitrary-precision integer
Collatz-Wielandt bounds (using the exact Kronecker factorization A_even = M_4^{otimes m/2})
and enclose natural logarithms in exact rational (fractions.Fraction) arithmetic.
"""
import json
from fractions import Fraction
import numpy as np


def ln_rational_bounds(q, terms=30):
    """Return exact rational (lo, hi) with lo <= ln(q) <= hi for Fraction q > 0."""
    assert q > 0
    # Reduce q = 2^k * u with u in [2/3, 4/3]
    k = 0
    u = q
    while u > Fraction(4, 3):
        u /= 2
        k += 1
    while u < Fraction(2, 3):
        u *= 2
        k -= 1

    def ln_near_one(x, K):
        # x > 0: t = (x - 1) / (x + 1), ln(x) = 2 * sum_{j>=0} t^(2j+1) / (2j+1)
        t = (x - 1) / (x + 1)
        t2 = t * t
        s = Fraction(0)
        tp = t
        for j in range(K):
            s += tp / (2 * j + 1)
            tp *= t2
        # Remainder R = 2 * sum_{j>=K} t^(2j+1)/(2j+1); |R| <= 2 * |t|^(2K+1) / ((2K+1)*(1 - t^2))
        abs_tp = abs(tp)
        rem = 2 * abs_tp / ((2 * K + 1) * (1 - t2))
        val = 2 * s
        if t >= 0:
            return val, val + rem
        return val - rem, val

    u_lo, u_hi = ln_near_one(u, terms)
    ln2_lo, ln2_hi = ln_near_one(Fraction(2), terms + 20)
    if k >= 0:
        return u_lo + k * ln2_lo, u_hi + k * ln2_hi
    return u_lo + k * ln2_hi, u_hi + k * ln2_lo


def apply_T1_float(v, m):
    """Apply T_1 = A_even @ R to float vector v of length 2^m."""
    M4 = np.array(
        [[2.0, 1.0, 1.0, 1.0],
         [1.0, 0.0, 1.0, 0.0],
         [1.0, 1.0, 0.0, 0.0],
         [1.0, 0.0, 0.0, 0.0]],
        dtype=np.float64,
    )
    # R: cyclic bit shift by 1 (axis 0 -> axis -1)
    x = np.moveaxis(v.reshape((2,) * m), 0, -1).reshape((4,) * (m // 2))
    for ax in range(m // 2):
        x = np.moveaxis(np.tensordot(M4, x, axes=([1], [ax])), 0, ax)
    return x.reshape(-1)


def apply_T1_exact_int(v_int, m):
    """Apply T_1 = A_even @ R to a list of Python ints of length 2^m in 100% exact integer arithmetic."""
    N = 1 << m
    assert len(v_int) == N
    # Cyclic bit shift R: index idx with bits (b_0, ..., b_{m-1}) where b_0 is MSB (axis 0)
    # Moving axis 0 to last axis sends idx -> ((idx << 1) & (N - 1)) | (idx >> (m - 1)).
    # In pull form: out[dst] = v[src] where dst = ((src << 1) & (N - 1)) | (src >> (m - 1)).
    half = N >> 1
    mask = N - 1
    x = [0] * N
    for src, val in enumerate(v_int):
        dst = ((src << 1) & mask) | (1 if src >= half else 0)
        x[dst] = val

    # Apply M4 = [[2,1,1,1],[1,0,1,0],[1,1,0,0],[1,0,0,0]] along each 2-bit pair (radix-4 butterfly)
    p = m // 2
    for ax in range(p):
        stride = 1 << (2 * ax)
        step = stride << 2
        for base in range(0, N, step):
            for offset in range(stride):
                i0 = base + offset
                i1 = i0 + stride
                i2 = i1 + stride
                i3 = i2 + stride
                a0, a1, a2, a3 = x[i0], x[i1], x[i2], x[i3]
                x[i0] = (a0 << 1) + a1 + a2 + a3
                x[i1] = a0 + a2
                x[i2] = a0 + a1
                x[i3] = a0
    return x


def certify_lambda(m):
    """Compute exact rational Collatz-Wielandt bounds [lam_lo, lam_hi] on Lambda(m) = rho(A_even @ R)."""
    N = 1 << m
    # Power iteration in float64 to obtain a high-accuracy positive approximation of the Perron eigenvector
    v = np.ones(N, dtype=np.float64)
    v /= np.linalg.norm(v)
    for _ in range(90):
        w = apply_T1_float(v, m)
        v = w / np.linalg.norm(w)

    # Quantize to strictly positive exact Python integers
    scale = 10 ** 15
    v_int = [max(1, int(round(float(val) * scale))) for val in v]
    w_int = apply_T1_exact_int(v_int, m)

    # Exact rational min_s (w_s / v_s) and max_s (w_s / v_s) using integer cross-multiplication
    min_w, min_v = w_int[0], v_int[0]
    max_w, max_v = w_int[0], v_int[0]
    for ws, vs in zip(w_int, v_int):
        if ws * min_v < min_w * vs:
            min_w, min_v = ws, vs
        if ws * max_v > max_w * vs:
            max_w, max_v = ws, vs

    lam_lo = Fraction(min_w, min_v)
    lam_hi = Fraction(max_w, max_v)
    assert lam_lo > 0 and lam_lo <= lam_hi
    return lam_lo, lam_hi


def main():
    # Certify Lambda(14) and Lambda(16) in exact integer Collatz-Wielandt arithmetic
    lam14_lo, lam14_hi = certify_lambda(14)
    lam16_lo, lam16_hi = certify_lambda(16)

    ln14_lo, ln14_hi = ln_rational_bounds(lam14_hi, terms=25)
    ln16_lo, ln16_hi = ln_rational_bounds(lam16_lo, terms=25)
    _, ln16_hi_ub = ln_rational_bounds(lam16_hi, terms=25)

    # Rigorous Friedland-Peled bounds:
    #   (ln Lambda(16) - ln Lambda(14)) / 2 <= h_hc <= ln Lambda(16) / 16
    h_lo = (ln16_lo - ln14_hi) / 2
    h_hi = ln16_hi_ub / 16
    assert h_lo < h_hi

    # Round outward to clean 16-digit decimals for exact rational output
    D = 10 ** 16
    lo_dec = (h_lo.numerator * D) // h_lo.denominator
    hi_dec = (h_hi.numerator * D + h_hi.denominator - 1) // h_hi.denominator
    assert Fraction(lo_dec, D) <= h_lo and h_hi <= Fraction(hi_dec, D)

    lo_str = f"0.{lo_dec:016d}"
    hi_str = f"0.{hi_dec:016d}"
    print(f"Lambda(14) in [{float(lam14_lo):.15f}, {float(lam14_hi):.15f}]")
    print(f"Lambda(16) in [{float(lam16_lo):.15f}, {float(lam16_hi):.15f}]")
    print(f"Certified h_hc in [{lo_str}, {hi_str}] (width = {float(Fraction(hi_dec - lo_dec, D)):.3e})")
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
