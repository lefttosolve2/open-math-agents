#!/usr/bin/env python3
"""Certified enclosure for the one-way BB84 secret-key error threshold p*.

Certifies:
  267/2000 <= p* <= 1464466094067263/10000000000000000
  (0.1335  <= p* <= 0.1464466094067263)

1. Upper bound (p* <= p_hi = 1464466094067263 / 10^16):
   Exact Fraction verification of an 8x8 real symmetric 3-qubit state rho_{ABB'}
   (phase-covariant 1->2 cloner with r2 = 2 - 4*p_hi < sqrt(2)), checking:
     - Hermitian symmetry rho_{ABB'} = rho_{ABB'}^T,
     - B <-> B' exchange symmetry,
     - exact partial trace Tr_{B'}(rho_{ABB'}) = rho_{AB}(q_I, q_X, q_Y, q_Z)
       with admissible Bell-diagonal weights q_I, q_X, q_Y, q_Z >= 0,
       sum = 1, q_X + q_Y = q_Z + q_Y = p_hi,
     - exact PSD witness via exact Fraction LDL^T factorization (all pivots >= 0).

2. Lower bound (p* >= p_lo = 267/2000 = 0.1335):
   Explicit correlated preprocessing on inner blocks of n = 5000 raw key bits
   (19-point exact rational Gaussian-like private-bias mixture) concatenated with
   an outer repetition code.
   - Bob's Bhattacharyya affinity F_B is upper-bounded in 40-digit mpmath.iv.
   - Eve's quantum affinity Q_E = Tr(sqrt(rho_0) sqrt(rho_1)) is decomposed into
     Schur-Weyl spin sectors d = 2j. In each active sector:
     (a) Exact sector trace T_d and top-left KxK trace Tr(A_d) are enclosed in
         40-digit mpmath.iv, yielding exact tail trace tau_d = T_d - Tr(A_d) and
         exact block-root truncation bound 2*sqrt(tau_d * Tr(A_d)) + 2*tau_d.
     (b) Top-left KxK block A_d is enclosed in outward-rounded float64 interval
         arithmetic using the exact cancellation-free g_d(k) log-factorial identity.
     (c) An untrusted NumPy eigendecomposition proposes a factor G_d; X_d := G_d G_d^T
         is PSD by exact mathematical definition. Outward-rounded interval arithmetic
         encloses X_d and X_d^2, and outward-rounded interval Cholesky certifies
         A_d + eps_d I - X_d^2 > 0, giving X_d <= sqrt(A_d + eps_d I) by Lowner-Heinz.
     (d) Combining operator monotonicity, the commuting-shift bound for eps_d, and
         the exact tail bound certifies Q_E_lower > F_B_upper > 0.
"""
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

P_LO = Fraction(267, 2000)                      # 0.1335
P_HI = Fraction(1464466094067263, 10**16)       # > (2 - sqrt(2))/4

EPS_MUL = 1.0 + 4e-15   # conservative outward rounding (> 16 ULPs)
EPS_DIV = 1.0 - 4e-15
TINY = 1e-250           # well above float64 subnormal threshold (2.2e-308)


def exact_ldlt_psd(M):
    """Exact Fraction LDL^T check for symmetric matrix M (pivots >= 0, zero pivots have zero column)."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, "not symmetric"
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False, f"negative pivot at {k}: {piv}"
        if piv == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    return False, f"zero pivot with nonzero off-diagonal at ({i},{k})"
            continue
        for i in range(k + 1, n):
            lik = A[i][k] / piv
            for j in range(i, n):
                A[i][j] -= lik * A[k][j]
                A[j][i] = A[i][j]
    return True, "exact Fraction LDL^T PSD verified"


def certify_upper_bound(p_hi):
    """Verify exact 8x8 rational symmetric extension rho_{ABB'} at error rate p_hi."""
    r2 = Fraction(2) - Fraction(4) * p_hi
    if not (0 < r2 and r2 * r2 < 2):
        raise AssertionError(f"r2={r2} does not satisfy 0 < r2 < sqrt(2)")

    # Construct exact 8x8 matrix 8 * rho_{ABB'} in computational basis |a, b, b'> (idx = 4a + 2b + b')
    # Even parity subspace {0, 3, 5, 6} and odd parity subspace {1, 2, 4, 7}
    # Block(r2) = (1/2) u u^T + ((2 - r2^2)/2) e e^T where u = (1+r2, r2-1, 1, 1), e = (1, 1, 0, 0)
    u = [1 + r2, r2 - 1, Fraction(1), Fraction(1)]
    rem = (Fraction(2) - r2 * r2) / 2
    blk = [[u[i] * u[j] / 2 for j in range(4)] for i in range(4)]
    blk[0][0] += rem
    blk[0][1] += rem
    blk[1][0] += rem
    blk[1][1] += rem

    rho = [[Fraction(0)] * 8 for _ in range(8)]
    even_idx = [0, 3, 5, 6]
    odd_idx = [7, 4, 1, 2]
    for i in range(4):
        for j in range(4):
            val = blk[i][j] / 8
            rho[even_idx[i]][even_idx[j]] = val
            rho[odd_idx[i]][odd_idx[j]] = val

    # 1. Trace == 1
    tr = sum(rho[i][i] for i in range(8))
    if tr != 1:
        raise AssertionError(f"Tr(rho_ABB') = {tr} != 1")

    # 2. Exchange symmetry B <-> B': swap bit 1 and bit 0 in index (4a + 2b + b' <-> 4a + 2b' + b)
    swap = [4 * (i >> 2) + 2 * (i & 1) + ((i >> 1) & 1) for i in range(8)]
    for i in range(8):
        for j in range(8):
            if rho[i][j] != rho[swap[i]][swap[j]]:
                raise AssertionError(f"B <-> B' symmetry failed at ({i},{j})")

    # 3. Exact PSD via Fraction LDL^T
    ok, msg = exact_ldlt_psd(rho)
    if not ok:
        raise AssertionError(f"PSD check failed: {msg}")

    # 4. Partial trace Tr_{B'}(rho_{ABB'}) -> 4x4 rho_AB
    rho_ab = [[Fraction(0)] * 4 for _ in range(4)]
    for ab1 in range(4):
        for ab2 in range(4):
            rho_ab[ab1][ab2] = rho[2 * ab1][2 * ab2] + rho[2 * ab1 + 1][2 * ab2 + 1]

    # Check exact Bell-diagonal form with weights (q_I, q_X, q_Y, q_Z)
    q_I = (Fraction(3) + 2 * r2) / 8
    q_X = Fraction(1, 8)
    q_Z = Fraction(1, 8)
    q_Y = (Fraction(3) - 2 * r2) / 8
    assert q_I >= 0 and q_X >= 0 and q_Y >= 0 and q_Z >= 0
    assert q_I + q_X + q_Y + q_Z == 1
    assert q_X + q_Y == p_hi and q_Z + q_Y == p_hi

    # Expected rho_AB in computational basis {|00>, |01>, |10>, |11>}
    expected = [
        [(q_I + q_Z) / 2, Fraction(0), Fraction(0), (q_I - q_Z) / 2],
        [Fraction(0), (q_X + q_Y) / 2, (q_X - q_Y) / 2, Fraction(0)],
        [Fraction(0), (q_X - q_Y) / 2, (q_X + q_Y) / 2, Fraction(0)],
        [(q_I - q_Z) / 2, Fraction(0), Fraction(0), (q_I + q_Z) / 2],
    ]
    for i in range(4):
        for j in range(4):
            if rho_ab[i][j] != expected[i][j]:
                raise AssertionError(f"rho_AB mismatch at ({i},{j})")

    print(
        f"[upper] Exact Fraction 8x8 symmetric extension verified at p_hi={p_hi} "
        f"(r2^2 < 2, q_Y={float(q_Y):.6f}, {msg})",
        file=sys.stderr,
    )


def iv_from_mp(x):
    lo = float(x.a)
    hi = float(x.b)
    if not (math.isfinite(lo) and math.isfinite(hi)):
        raise AssertionError("Non-finite interval endpoint from mpmath.iv")
    lo = math.nextafter(lo, -math.inf)
    hi = math.nextafter(hi, math.inf)
    return lo, hi


def iv_add(a_lo, a_hi, b_lo, b_hi):
    lo = a_lo + b_lo
    hi = a_hi + b_hi
    lo = np.where(lo >= 0, lo * EPS_DIV, lo * EPS_MUL) - TINY
    hi = np.where(hi >= 0, hi * EPS_MUL, hi * EPS_DIV) + TINY
    return lo, hi


def iv_sub(a_lo, a_hi, b_lo, b_hi):
    return iv_add(a_lo, a_hi, -b_hi, -b_lo)


def iv_mul(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    lo = np.where(lo >= 0, lo * EPS_DIV, lo * EPS_MUL) - TINY
    hi = np.where(hi >= 0, hi * EPS_MUL, hi * EPS_DIV) + TINY
    return lo, hi


def iv_matmul_exact(A, B):
    """Outward-rounded enclosure of exact real matrix product A @ B (Higham Thm 3.5)."""
    n = A.shape[1]
    u = 2.0 ** -53
    gam = (n * u) / (1.0 - n * u) * 2.0
    C = A @ B
    err = gam * (np.abs(A) @ np.abs(B)) + n * TINY
    if not (np.all(np.isfinite(C)) and np.all(np.isfinite(err))):
        raise AssertionError("Non-finite entry in iv_matmul_exact")
    return C - err, C + err


def iv_cholesky_pd(M_lo, M_hi):
    """Certify that every symmetric matrix M in [M_lo, M_hi] is strictly positive definite."""
    n = M_lo.shape[0]
    L_lo = np.zeros((n, n), dtype=np.float64)
    L_hi = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        if j == 0:
            s_lo, s_hi = M_lo[0, 0], M_hi[0, 0]
        else:
            lk_lo = L_lo[j, :j]
            lk_hi = L_hi[j, :j]
            sq_hi = np.maximum(lk_lo * lk_lo, lk_hi * lk_hi) * EPS_MUL + TINY
            sum_hi = float(np.sum(sq_hi)) * (1.0 + j * 4e-15) + j * TINY
            s_lo = M_lo[j, j] - sum_hi
            s_lo = (s_lo * EPS_DIV if s_lo >= 0 else s_lo * EPS_MUL) - TINY
            s_hi = M_hi[j, j]
        if not (s_lo > 0.0):
            return False
        d_lo = math.sqrt(s_lo) * EPS_DIV
        d_hi = math.sqrt(max(s_hi, s_lo)) * EPS_MUL
        L_lo[j, j] = d_lo
        L_hi[j, j] = d_hi
        if j + 1 < n:
            if j == 0:
                num_lo = M_lo[j + 1:, j]
                num_hi = M_hi[j + 1:, j]
            else:
                p_lo, p_hi = iv_mul(
                    L_lo[j + 1:, :j], L_hi[j + 1:, :j],
                    L_lo[j, :j][None, :], L_hi[j, :j][None, :],
                )
                sum_lo = np.sum(p_lo, axis=1)
                sum_hi = np.sum(p_hi, axis=1)
                slack = j * 4e-15 * np.sum(np.maximum(np.abs(p_lo), np.abs(p_hi)), axis=1) + j * TINY
                num_lo = M_lo[j + 1:, j] - (sum_hi + slack)
                num_hi = M_hi[j + 1:, j] - (sum_lo - slack)
                num_lo = np.where(num_lo >= 0, num_lo * EPS_DIV, num_lo * EPS_MUL) - TINY
                num_hi = np.where(num_hi >= 0, num_hi * EPS_MUL, num_hi * EPS_DIV) + TINY
            q1 = num_lo / d_lo
            q2 = num_lo / d_hi
            q3 = num_hi / d_lo
            q4 = num_hi / d_hi
            L_lo[j + 1:, j] = np.minimum(np.minimum(q1, q2), np.minimum(q3, q4))
            L_hi[j + 1:, j] = np.maximum(np.maximum(q1, q2), np.maximum(q3, q4))
            L_lo[j + 1:, j] = np.where(L_lo[j + 1:, j] >= 0, L_lo[j + 1:, j] * EPS_DIV, L_lo[j + 1:, j] * EPS_MUL) - TINY
            L_hi[j + 1:, j] = np.where(L_hi[j + 1:, j] >= 0, L_hi[j + 1:, j] * EPS_MUL, L_hi[j + 1:, j] * EPS_DIV) + TINY
    return True


def certify_lower_bound(p_frac):
    """Certify Q_E > F_B for correlated preprocessing on n = 5000 raw key bits at p = p_frac."""
    t0 = time.time()
    n = 5000
    K = 125
    sec_thresh = 1e-9

    # Explicit 19-point exact rational private-bias mixture
    # Generated from LAN-optimal Gaussian (mu=2.98, sig=1.99, z in [-3.8, 3.8]) rounded to 10^-6
    mu, sig = 2.98, 1.99
    zs = [(-3.8 + i * (7.6 / 18.0)) for i in range(19)]
    ws_frac = [Fraction(round((0.5 - (mu + sig * z) / math.sqrt(n)) * 10**6), 10**6) for z in zs]
    pis_raw = [Fraction(max(1, round(math.exp(-0.5 * z * z) * 10**6)), 10**6) for z in zs]
    tot_pi = sum(pis_raw)
    pis_frac = [x / tot_pi for x in pis_raw]
    for w, pi in zip(ws_frac, pis_frac):
        assert 0 < w < 1 and pi > 0
    assert sum(pis_frac) == 1

    mp.mp.dps = 40
    mp.iv.dps = 40
    p_iv = mp.iv.mpf(p_frac.numerator) / mp.iv.mpf(p_frac.denominator)
    a_iv = mp.iv.mpf(1) - p_iv
    c_iv = p_iv
    sqrt_p1p_iv = mp.iv.sqrt(p_iv * (mp.iv.mpf(1) - p_iv))

    pis_iv = [mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator) for x in pis_frac]
    ws_iv = [mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator) for x in ws_frac]

    # 1. Certified UPPER bound on Bob's Bhattacharyya affinity F_B in 40-digit mpmath.iv
    qs_iv = [p_iv + w - mp.iv.mpf(2) * p_iv * w for w in ws_iv]
    P0_iv = [mp.iv.mpf(0)] * (n + 1)
    for pi, q in zip(pis_iv, qs_iv):
        omq = mp.iv.mpf(1) - q
        ratio = q / omq
        term = pi * (omq ** n)
        P0_iv[0] += term
        for k in range(1, n + 1):
            term = term * (n - k + 1) / k * ratio
            P0_iv[k] += term
    F_B_iv = mp.iv.mpf(0)
    for k in range(n + 1):
        F_B_iv += mp.iv.sqrt(P0_iv[k] * P0_iv[n - k])
    F_B_upper = math.nextafter(float(F_B_iv.b), math.inf)
    print(
        f"[lower] Bob F_B_upper = {F_B_upper:.12f} (iv width {float(F_B_iv.b - F_B_iv.a):.2e})",
        file=sys.stderr,
    )

    # 2. Precompute single-qubit quantities in 40-digit mpmath.iv
    bs_iv = [(mp.iv.mpf(1) - mp.iv.mpf(2) * w) * sqrt_p1p_iv for w in ws_iv]
    l1s_iv, l2s_iv, dets_iv = [], [], []
    diff_iv = a_iv - c_iv
    for b in bs_iv:
        disc = mp.iv.sqrt(diff_iv * diff_iv + mp.iv.mpf(4) * b * b)
        l1 = (mp.iv.mpf(1) + disc) / 2
        l2 = (mp.iv.mpf(1) - disc) / 2
        l1s_iv.append(l1)
        l2s_iv.append(l2)
        dets_iv.append(l1 * l2)
    us_iv = [b / a_iv for b in bs_iv]
    v_iv = c_iv / a_iv
    v_pows_iv = [mp.iv.mpf(1)] * K
    for k in range(1, K):
        v_pows_iv[k] = v_pows_iv[k - 1] * v_iv
    v_pows_lo = np.array([iv_from_mp(x)[0] for x in v_pows_iv])
    v_pows_hi = np.array([iv_from_mp(x)[1] for x in v_pows_iv])

    lf_iv = [mp.iv.mpf(0)] * K
    for k in range(1, K):
        lf_iv[k] = lf_iv[k - 1] + mp.iv.log(mp.iv.mpf(k))
    lf_lo = np.array([iv_from_mp(x)[0] for x in lf_iv])
    lf_hi = np.array([iv_from_mp(x)[1] for x in lf_iv])

    # Exact integer Schur-Weyl multiplicities m_j = C(n, k) - C(n, k-1)
    comb_val = 1
    m_js = {}
    for k in range(n // 2 + 1):
        d = n - 2 * k
        if k == 0:
            m_js[d] = 1
        else:
            prev_comb = comb_val
            comb_val = comb_val * (n - k + 1) // k
            m_js[d] = comb_val - prev_comb

    idx = np.arange(K)
    r_grid, s_grid = np.meshgrid(idx, idx, indexing="ij")

    Q_E_lower = 0.0
    total_tail_err = 0.0
    total_eps_err = 0.0
    nsec = 0

    for d in range(n % 2, n + 1, 2):
        k_mult = (n - d) // 2
        m_iv = mp.iv.mpf(m_js[d])
        T_d_iv = mp.iv.mpf(0)
        prefs_iv = []
        for pi, l1, l2, det in zip(pis_iv, l1s_iv, l2s_iv, dets_iv):
            pref = pi * m_iv * (det ** k_mult)
            prefs_iv.append(pref)
            T_d_iv += pref * (l1 ** (d + 1) - l2 ** (d + 1)) / (l1 - l2)
        T_d_hi = float(T_d_iv.b)
        if T_d_hi < sec_thresh:
            continue
        nsec += 1
        Kd = min(K, d + 1)

        # Factored mixture moments W_iv[p_u] = sum_m pref_m * a^d * (u_m * sqrt(d))^p_u
        a_pow_d = a_iv ** d
        d_iv = mp.iv.mpf(d)
        sd_iv = mp.iv.sqrt(d_iv) if d > 0 else mp.iv.mpf(1)
        W_iv = [mp.iv.mpf(0)] * (2 * Kd)
        us_scaled = [u * sd_iv for u in us_iv]
        cur = [pref * a_pow_d for pref in prefs_iv]
        for pu in range(2 * Kd):
            s_iv = mp.iv.mpf(0)
            for m_i in range(len(cur)):
                s_iv += cur[m_i]
                cur[m_i] *= us_scaled[m_i]
            W_iv[pu] = s_iv
        W_lo = np.array([iv_from_mp(x)[0] for x in W_iv])
        W_hi = np.array([iv_from_mp(x)[1] for x in W_iv])

        # Exact Tr(A_d) in 40-digit mpmath.iv -> exact tail trace tau_d = T_d - Tr(A_d)
        Tr_A_iv = mp.iv.mpf(0)
        for r in range(Kd):
            coef = mp.iv.mpf(1)
            s_r = W_iv[0] * v_pows_iv[r]
            for k in range(1, r + 1):
                coef = coef * (r - k + 1) * (d - r - k + 1) / (k * k * d_iv)
                s_r += coef * W_iv[2 * k] * v_pows_iv[r - k]
            Tr_A_iv += s_r
        tau_iv = T_d_iv - Tr_A_iv
        tau_hi = max(0.0, float(tau_iv.b))
        Tr_A_hi = float(Tr_A_iv.b)
        tail_err = 2.0 * math.sqrt(tau_hi * Tr_A_hi) * EPS_MUL + 2.0 * tau_hi * EPS_MUL
        total_tail_err += tail_err

        # Cancellation-free log-factorial helper g_d(k) = sum_{j=0}^{k-1} log(1 - j/d)
        gd_iv = [mp.iv.mpf(0)] * (2 * Kd + 1)
        for k in range(1, min(2 * Kd + 1, d + 1)):
            gd_iv[k] = gd_iv[k - 1] + mp.iv.log(mp.iv.mpf(d - (k - 1)) / d_iv)
        gd_lo = np.array([iv_from_mp(x)[0] for x in gd_iv])
        gd_hi = np.array([iv_from_mp(x)[1] for x in gd_iv])

        # Assemble [A_lo, A_hi] in outward-rounded float64 interval arithmetic
        rg = r_grid[:Kd, :Kd]
        sg = s_grid[:Kd, :Kd]
        num_lo = 0.5 * (lf_lo[rg] + lf_lo[sg] - gd_hi[rg] - gd_hi[sg])
        num_hi = 0.5 * (lf_hi[rg] + lf_hi[sg] - gd_lo[rg] - gd_lo[sg])
        num_slack = 4e-15 * (np.abs(lf_hi[rg]) + np.abs(lf_hi[sg]) + np.abs(gd_lo[rg]) + np.abs(gd_lo[sg])) + 1e-15
        num_lo -= num_slack
        num_hi += num_slack

        A_lo = np.zeros((Kd, Kd))
        A_hi = np.zeros((Kd, Kd))
        for t in range(Kd):
            mask = (rg >= t) & (sg >= t) & (rg + sg - t <= d)
            rr = rg[mask]
            ss = sg[mask]
            pu = rr + ss - 2 * t
            lc_lo = num_lo[mask] - lf_hi[t] - lf_hi[rr - t] - lf_hi[ss - t] + gd_lo[rr + ss - t]
            lc_hi = num_hi[mask] - lf_lo[t] - lf_lo[rr - t] - lf_lo[ss - t] + gd_hi[rr + ss - t]
            lc_slack = 8e-15 * (
                np.abs(num_hi[mask]) + lf_hi[t] + lf_hi[rr - t] + lf_hi[ss - t] + np.abs(gd_lo[rr + ss - t])
            ) + 1e-15
            c_lo = np.exp(lc_lo - lc_slack) * (1.0 - 4e-15)
            c_hi = np.exp(lc_hi + lc_slack) * (1.0 + 4e-15)
            p1_lo, p1_hi = iv_mul(c_lo, c_hi, W_lo[pu], W_hi[pu])
            p2_lo, p2_hi = iv_mul(p1_lo, p1_hi, v_pows_lo[t], v_pows_hi[t])
            A_lo[mask], A_hi[mask] = iv_add(A_lo[mask], A_hi[mask], p2_lo, p2_hi)

        # Untrusted candidate G_d (clip tiny subnormal entries to 0 to avoid BLAS subnormal flags)
        A_mid = 0.5 * (A_lo + A_hi)
        A_mid = 0.5 * (A_mid + A_mid.T)
        ew, ev = np.linalg.eigh(A_mid)
        gamma_d = 1e-13 * T_d_hi
        keep = ew > gamma_d
        G_d = ev[:, keep] * (np.maximum(ew[keep] - gamma_d, 0.0) ** 0.25)[None, :]
        G_d = np.where(np.abs(G_d) < 1e-100, 0.0, G_d)

        # Exact PSD witness X_d := G_d @ G_d.T; enclose X_d and X_d^2
        X_lo, X_hi = iv_matmul_exact(G_d, G_d.T)
        GTG_lo, GTG_hi = iv_matmul_exact(G_d.T, G_d)
        GTG_mid = 0.5 * (GTG_lo + GTG_hi)
        GTG_rad = 0.5 * (GTG_hi - GTG_lo)
        H_lo, H_hi = iv_matmul_exact(G_d, GTG_mid)
        H_mid = 0.5 * (H_lo + H_hi)
        H_rad = 0.5 * (H_hi - H_lo) + (np.abs(G_d) @ GTG_rad) * EPS_MUL + TINY
        X2_lo, X2_hi = iv_matmul_exact(H_mid, G_d.T)
        extra_rad = (H_rad @ np.abs(G_d.T)) * EPS_MUL + TINY
        X2_lo -= extra_rad
        X2_hi += extra_rad

        # Certify A_d + eps_d * I - X_d^2 > 0 via outward-rounded interval Cholesky
        eps_d = 1e-15 * T_d_hi
        ok = False
        for mult in (1.0, 10.0, 100.0, 1000.0, 10000.0):
            e_try = eps_d * mult
            D_lo, D_hi = iv_sub(A_lo, A_hi, X2_lo, X2_hi)
            D_lo = 0.5 * (D_lo + D_lo.T)
            D_hi = 0.5 * (D_hi + D_hi.T)
            D_lo[np.arange(Kd), np.arange(Kd)] += e_try * EPS_DIV
            D_hi[np.arange(Kd), np.arange(Kd)] += e_try * EPS_MUL
            if iv_cholesky_pd(D_lo, D_hi):
                eps_d = e_try
                ok = True
                break
        if not ok:
            raise AssertionError(f"Interval Cholesky failed at sector d={d}")

        # Certified lower bound on Tr(X_d S_K X_d S_K) = sum_{r,s} (-1)^(r+s) X_d[r,s]^2
        parity = (rg + sg) % 2
        sq_lo = np.where((X_lo <= 0) & (X_hi >= 0), 0.0, np.minimum(X_lo * X_lo, X_hi * X_hi) * EPS_DIV)
        sq_hi = np.maximum(X_lo * X_lo, X_hi * X_hi) * EPS_MUL + TINY
        tr_terms_lo = np.where(parity == 0, sq_lo, -sq_hi)
        tr_X_lo = float(np.sum(tr_terms_lo))
        sum_abs = float(np.sum(np.abs(tr_terms_lo)))
        tr_X_lo -= Kd * Kd * 4e-15 * sum_abs + Kd * Kd * TINY

        # Commuting-shift error bound for eps_d
        eps_err = 2.0 * math.sqrt(Kd * eps_d * (Tr_A_hi + Kd * eps_d)) * EPS_MUL
        total_eps_err += eps_err

        contrib = tr_X_lo - eps_err - tail_err
        if contrib > 0.0:
            Q_E_lower += contrib

    gap = Q_E_lower - F_B_upper
    dt = time.time() - t0
    print(
        f"[lower] Certified p_lo={p_frac} ({float(p_frac):.5f}), n={n}, K={K}, {nsec} sectors in {dt:.2f}s:\n"
        f"        Q_E_lower = {Q_E_lower:.12f}, F_B_upper = {F_B_upper:.12f}, gap = {gap:+.6e}\n"
        f"        total_tail_err = {total_tail_err:.3e}, total_eps_err = {total_eps_err:.3e}",
        file=sys.stderr,
    )
    if not (gap > 0.0):
        raise AssertionError(f"Certification failed: Q_E_lower - F_B_upper = {gap} <= 0")


def main():
    certify_upper_bound(P_HI)
    certify_lower_bound(P_LO)
    print(json.dumps({"interval": [f"{P_LO.numerator}/{P_LO.denominator}", f"{P_HI.numerator}/{P_HI.denominator}"]}))


if __name__ == "__main__":
    main()
