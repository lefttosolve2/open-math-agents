#!/usr/bin/env python3
"""Certified upper bound on the Haldane gap of the spin-2 Heisenberg chain.

Proves Delta in [0, b] with exact rational endpoints using:
1. Lieb-Mattis unique singlet ground state + Bijl-Feynman variational bound
   for O = S_1^z - S_2^z, giving Delta(L) <= -3 e_0(L) / (6 - e_0(L))
   for all even L >= 4.
2. A 5-site translation-invariant weighted Anderson cluster lower bound
   e_0(L) >= lambda_min(H_5), certified in mpmath interval arithmetic (50 dps)
   via Cholesky factorization L L^T approx H_5 - mu I and Weyl's inequality.
"""

import json
import sys
from fractions import Fraction
import numpy as np
import mpmath as mp


def verify_commutator_identities():
    """Verify the two-site spin-2 double-commutator identities numerically
    as a sanity check on the exact algebraic formula used in README.md."""
    S = 2
    mvals = np.array([2, 1, 0, -1, -2], dtype=np.float64)
    Sz = np.diag(mvals)
    Sp = np.zeros((5, 5))
    for i in range(4):
        m = mvals[i + 1]
        Sp[i, i + 1] = np.sqrt(S * (S + 1) - m * (m + 1))
    Sm = Sp.T
    Sx = 0.5 * (Sp + Sm)
    Sy = -0.5j * (Sp - Sm)
    I5 = np.eye(5)

    h12 = np.kron(Sx, Sx) + np.kron(Sy, Sy) + np.kron(Sz, Sz)
    xy12 = np.kron(Sx, Sx) + np.kron(Sy, Sy)
    Sz1 = np.kron(Sz, I5)
    Sz2 = np.kron(I5, Sz)

    def comm(A, B):
        return A @ B - B @ A

    # [Sz1, [h12, Sz1]] == -xy12
    err1 = np.max(np.abs(comm(Sz1, comm(h12, Sz1)) + xy12))
    # [Sz1 - Sz2, [h12, Sz1 - Sz2]] == -4 * xy12
    err2 = np.max(np.abs(comm(Sz1 - Sz2, comm(h12, Sz1 - Sz2)) + 4.0 * xy12))
    assert err1 < 1e-12 and err2 < 1e-12, f"Commutator check failed: {err1}, {err2}"


def build_Sz0_basis(M):
    states = []

    def rec(pos, s, code):
        if pos == M:
            if s == 0:
                states.append(code)
            return
        rem = M - 1 - pos
        for d in range(5):
            ns = s + (2 - d)
            if abs(ns) <= 2 * rem:
                rec(pos + 1, ns, code * 5 + d)

    rec(0, 0, 0)
    return states


def main():
    verify_commutator_identities()

    M = 5
    states = build_Sz0_basis(M)
    idx = {s: i for i, s in enumerate(states)}
    dim = len(states)
    pow5 = [5 ** (M - 1 - k) for k in range(M)]
    dig = [[(s // pow5[j]) % 5 for j in range(M)] for s in states]

    # Exact rational weights for the 5-site translation-invariant cluster operator:
    # Nearest-neighbor weights sum to 1/5 + 3/10 + 3/10 + 1/5 = 1.
    # Next-nearest-neighbor weights sum to 1/25 - 2/25 + 1/25 = 0.
    pair_weights = [
        (0, 1, Fraction(1, 5)),
        (1, 2, Fraction(3, 10)),
        (2, 3, Fraction(3, 10)),
        (3, 4, Fraction(1, 5)),
        (0, 2, Fraction(1, 25)),
        (1, 3, Fraction(-2, 25)),
        (2, 4, Fraction(1, 25)),
    ]

    # Spin-2 raising matrix squared entries: S(S+1) - m(m+1) for m = 1, 0, -1, -2
    # d in {0,1,2,3,4} corresponds to m = 2 - d.
    # Sp[d-1, d] = sqrt(6 - (2-d)*(3-d)) for d in {1,2,3,4}
    # Sm[d+1, d] = sqrt(6 - (2-d)*(1-d)) for d in {0,1,2,3}
    mp.mp.dps = 50
    mp.iv.dps = 50

    sp_iv = [None] + [mp.iv.sqrt(6 - (2 - d) * (3 - d)) for d in range(1, 5)]
    sm_iv = [mp.iv.sqrt(6 - (2 - d) * (1 - d)) for d in range(4)] + [None]

    sp_fl = [0.0] + [float(mp.sqrt(6 - (2 - d) * (3 - d))) for d in range(1, 5)]
    sm_fl = [float(mp.sqrt(6 - (2 - d) * (1 - d))) for d in range(4)] + [0.0]

    # Build float64 matrix H_fl to find Cholesky factor L of H - mu * I
    H_fl = np.zeros((dim, dim), dtype=np.float64)
    # Also store sparse exact/interval entries of H_5: list of (row, col, iv_val)
    H_iv = {}

    def add_iv(r, c, val):
        if (r, c) in H_iv:
            H_iv[(r, c)] = H_iv[(r, c)] + val
        else:
            H_iv[(r, c)] = val

    for i, j, w in pair_weights:
        w_fl = float(w)
        w_iv = mp.iv.mpf(w.numerator) / mp.iv.mpf(w.denominator)
        half_w_iv = w_iv / 2
        for k, s in enumerate(states):
            d1, d2 = dig[k][i], dig[k][j]
            m1, m2 = 2 - d1, 2 - d2
            # Diagonal Sz_i Sz_j term
            H_fl[k, k] += w_fl * (m1 * m2)
            add_iv(k, k, w_iv * (m1 * m2))
            # Off-diagonal 1/2 (Sp_i Sm_j + Sm_i Sp_j)
            if d1 > 0 and d2 < 4:
                k2 = idx[s - pow5[i] + pow5[j]]
                H_fl[k, k2] += 0.5 * w_fl * sp_fl[d1] * sm_fl[d2]
                add_iv(k, k2, half_w_iv * sp_iv[d1] * sm_iv[d2])
            if d1 < 4 and d2 > 0:
                k2 = idx[s + pow5[i] - pow5[j]]
                H_fl[k, k2] += 0.5 * w_fl * sm_fl[d1] * sp_fl[d2]
                add_iv(k, k2, half_w_iv * sm_iv[d1] * sp_iv[d2])

    # Compute float minimum eigenvalue and shift mu slightly below it for Cholesky
    eig0 = float(np.linalg.eigvalsh(H_fl)[0])
    mu_frac = Fraction(int(np.floor((eig0 - 1e-4) * 100000)), 100000)
    mu_fl = float(mu_frac)
    mu_iv = mp.iv.mpf(mu_frac.numerator) / mp.iv.mpf(mu_frac.denominator)

    # Floating-point Cholesky factorization of B = H_fl - mu_fl * I
    B_fl = H_fl - mu_fl * np.eye(dim)
    L_fl = np.linalg.cholesky(B_fl)  # lower triangular: L_fl @ L_fl.T approx B_fl

    # Rigorous interval bound on || (H_5 - mu I) - L_fl L_fl^T ||_inf
    # Note: every float64 entry of L_fl is an exact dyadic rational!
    # We compute E = B - L L^T in mpmath.iv (50 dps) row by row.
    # For speed, convert L_fl to mpmath.iv exact mpf (mp.iv.mpf(float) is exact for binary floats).
    L_iv = [[mp.iv.mpf(float(L_fl[r, c])) if c <= r else None for c in range(r + 1)] for r in range(dim)]

    max_row_sum = mp.mpf(0)
    for r in range(dim):
        row_sum = mp.mpf(0)
        Lr = L_iv[r]
        for c in range(dim):
            # (L L^T)_{r,c} = sum_{t=0}^{min(r,c)} L[r,t] * L[c,t]
            lim = r if r < c else c
            Lc = L_iv[c]
            acc = mp.iv.mpf(0)
            for t in range(lim + 1):
                acc += Lr[t] * Lc[t]
            b_rc = H_iv.get((r, c), mp.iv.mpf(0))
            if r == c:
                b_rc = b_rc - mu_iv
            diff = b_rc - acc
            # Rigorous upper bound on |diff|
            mag = max(abs(mp.mpf(diff.a)), abs(mp.mpf(diff.b)))
            row_sum += mag
        if row_sum > max_row_sum:
            max_row_sum = row_sum

    # By Weyl's inequality, since L L^T >= 0:
    # lambda_min(H_5) >= mu - max_row_sum
    # Convert to an exact rational lower bound e_lower (rounded down to 10^-6).
    e_lower_iv = mu_iv - mp.iv.mpf(max_row_sum)
    scale = 10 ** 6
    e_lower_num = int(mp.floor(mp.mpf(e_lower_iv.a) * scale))
    e_lower = Fraction(e_lower_num, scale)
    assert e_lower < 0

    # Bijl-Feynman upper bound: Delta(L) <= -3 * e_0(L) / (6 - e_0(L))
    # Since f(x) = -3x / (6 - x) is strictly decreasing for x < 6,
    # e_0(L) >= e_lower implies Delta(L) <= -3 * e_lower / (6 - e_lower).
    b_exact = (-3 * e_lower) / (6 - e_lower)

    print(f"dim={dim}, eig0={eig0:.8f}, mu={mu_frac}, ||E||_inf<={float(max_row_sum):.3e}", file=sys.stderr)
    print(f"certified e_lower = {e_lower} ({float(e_lower):.8f})", file=sys.stderr)
    print(f"certified upper bound b = {b_exact} ({float(b_exact):.8f})", file=sys.stderr)

    print(json.dumps({"interval": ["0", f"{b_exact.numerator}/{b_exact.denominator}"]}))


if __name__ == "__main__":
    main()
