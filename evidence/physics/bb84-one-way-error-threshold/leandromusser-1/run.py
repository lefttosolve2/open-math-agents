#!/usr/bin/env python3
"""
Rigorous interval-certified lower and upper bounds on the one-way BB84
secret-key error threshold p*:
    1327/10000 <= p* <= 146447/1000000   (0.1327 <= p* <= 0.146447).

Proof overview:
1. Lower bound (p* >= 1327/10000 = 0.1327):
   - Protocol: correlated preprocessing on an inner block of n = 250 raw key bits
     with a 15-point rational private-bias mixture {(w_l, eta_l)}, concatenated
     with an outer M-fold repetition code (one-way Alice -> Bob communication).
   - Reduction over all admissible Bell-diagonal states (q_X + q_Y = q_Z + q_Y = p):
     At q_Y = p^2, Eve's single-qubit state given X = x is unitarily equivalent to
     pure states |psi_0>, |psi_1> with overlap |<psi_0|psi_1>| = 1 - 2p (tensored
     with an independent classical register). For every q_Y in [0, p], the Uhlmann
     fidelity of Eve's single-qubit states satisfies
         F(rho_0(q_Y), rho_1(q_Y)) = (1-p)|lam_0| + p|lam_1| >= 1 - 2p,
     so a single-qubit CPTP map E maps |psi_x><psi_x| -> rho_x(q_Y) (Jozsa-Schlienz /
     Chefles-Jozsa-Winter 2004). By Data Processing for Holevo information,
     H(V | U E^{nM})_{q_Y} >= H(V | U E^{nM})_{q_Y = p^2} for all q_Y in [0, p].
   - Rate positivity from Q_E > F_B:
     Using h_2(t) <= 2 sqrt(t(1-t)), Bob's equivocation obeys H(V | U Y^{nM}) <= F_B^M.
     Using 1 - chi(rho_0, rho_1) >= 1 - ||rho_0 - rho_1||_1 / 2 = 2 P_err(rho_0, rho_1)
     (Ruskai-Stillinger 1990 / Audenaert 2014) and the Quantum Chernoff Bound
     (Audenaert et al. 2007; Nussbaum-Szkola 2009) together with rho_1 = Z^{n} rho_0 Z^{n}
     (which fixes s = 1/2), lim_{M->inf} (1/M) ln H(V | U E^{nM}) >= ln Q_E where
     Q_E = Tr(sqrt(rho_0) sqrt(rho_1)). Thus Q_E > F_B implies r(p) > 0 for large M.
   - Exact/interval verification:
     * F_B is upper-bounded in 100% exact Fraction + integer isqrt arithmetic.
     * Each Schur-Weyl spin-j block A^{(j)} = mult(n, 2j) rho_0^{(j)} is enclosed via
       the exact Dicke-basis Cholesky factorization M^{otimes 2j}|_{Sym^{2j}} = L L^T
       using outward-rounded IEEE-754 interval arithmetic.
     * For each active block we define an exact PSD witness S := G G^T >= 0 and bound
       ||sqrt(A^{(j)}) - S||_F via the Powers-Stormer inequality
       ||sqrt(A) - S||_F^2 <= ||A - S^2||_1 <= sqrt(d) ||A - S^2||_F.
     * Dropping tail spin sectors only lowers Q_E because Tr(sqrt(A) Z sqrt(A) Z) >= 0.
     * We verify Q_E_lower > F_B_upper strictly.

2. Upper bound (p* <= 146447/1000000 = 0.146447):
   - Exact rational 8x8 symmetric extension rho_{ABB'} (phase-covariant 1->2 cloner
     with rational off-diagonal parameter r_2 = 1414212/1000000 < sqrt(2)) verified
     in 100% exact Fraction arithmetic: symmetry under B <-> B', PSD via exact LDL^T,
     and Tr_{B'}(rho_{ABB'}) equal to the admissible Bell-diagonal state at
     p_u = (2 - r_2)/4 = 146447/1000000. Mixing with I_8/8 extends to all p >= p_u.
"""

import json
import math
import time
from fractions import Fraction
import numpy as np

INF = float("inf")
NINF = float("-inf")
EPS_CONSERVATIVE = 2.0 ** -52  # 2 * IEEE-754 float64 unit roundoff


def verify_upper_bound_symmetric_extension(p_u):
    """
    Exact Fraction verification of an 8x8 symmetric extension rho_{ABB'}
    whose marginal rho_{AB} = Tr_{B'}(rho_{ABB'}) is Bell-diagonal with
    q_X + q_Y = q_Z + q_Y = p_u = 146447/1000000.
    Works in the Y-eigenbasis (local unitary on A, B, B'), where rho_{ABB'} is real.
    """
    r2 = 2 - 4 * p_u
    assert r2 == Fraction(1414212, 1000000)
    assert r2 * r2 < 2, "r2 must be strictly less than sqrt(2)"

    # Build exact 8x8 rational matrix rho_{ABB'} in basis |a, b, b'> (0..7)
    # From 0.5*|psi_0><psi_0| + 0.5*|psi_1><psi_1| with sqrt(2) replaced by r2:
    #   |psi_0> = (1/sqrt(2))|000> + (1/2)(|101> + |110>)
    #   |psi_1> = (1/sqrt(2))|111> + (1/2)(|001> + |010>)
    # Diagonal: |000>, |111> have 1/4; |001>, |010>, |101>, |110> have 1/8; |011>, |100> have 0.
    # Off-diagonal:
    #   (|001>, |010>) and (|101>, |110>): 1/8
    #   (|000>, |101>), (|000>, |110>), (|111>, |001>), (|111>, |010>): r2 / 8
    rho = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    rho[0][0] = Fraction(1, 4)
    rho[7][7] = Fraction(1, 4)
    for idx in (1, 2, 5, 6):
        rho[idx][idx] = Fraction(1, 8)
    rho[1][2] = rho[2][1] = Fraction(1, 8)
    rho[5][6] = rho[6][5] = Fraction(1, 8)
    off = r2 / 8
    for i, j in ((0, 5), (0, 6), (7, 1), (7, 2)):
        rho[i][j] = rho[j][i] = off

    # 1. Check trace == 1 and symmetry under B <-> B' (swapping bits 1 and 0)
    assert sum(rho[i][i] for i in range(8)) == 1
    def swap_bb(idx):
        a = (idx >> 2) & 1
        b = (idx >> 1) & 1
        bp = idx & 1
        return (a << 2) | (bp << 1) | b
    for i in range(8):
        for j in range(8):
            assert rho[i][j] == rho[swap_bb(i)][swap_bb(j)], "Not symmetric under B <-> B'"

    # 2. Check PSD via exact rational LDL^T with zero-pivot handling
    A = [row[:] for row in rho]
    for k in range(8):
        piv = A[k][k]
        assert piv >= 0, f"Negative pivot {piv} at k={k}"
        if piv == 0:
            for i in range(k, 8):
                assert A[i][k] == 0 and A[k][i] == 0, "Nonzero off-diagonal with zero pivot"
            continue
        for i in range(k + 1, 8):
            f = A[i][k] / piv
            for j in range(k + 1, 8):
                A[i][j] -= f * A[k][j]
            A[i][k] = Fraction(0)

    # 3. Partial trace over B' -> 4x4 rho_{AB} in Y-eigenbasis
    rho_ab = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            rho_ab[i][j] = rho[2 * i][2 * j] + rho[2 * i + 1][2 * j + 1]

    # Bell-basis check (in Y-eigenbasis, Phi+, Phi-, Psi+, Psi- map to Pauli weights I, Y, X, Z):
    # Specifically, Bell states B_0=(|00>+|11>)/sqrt(2), B_1=(|00>-|11>)/sqrt(2),
    # B_2=(|01>+|10>)/sqrt(2), B_3=(|01>-|10>)/sqrt(2).
    # Note: local unitary R_x(pi/2) x R_x(pi/2) maps Z <-> Y and preserves X, so
    # eigenvalues of rho_{AB} in this Bell basis are (q_I, q_Y, q_X, q_Z).
    q_I = (rho_ab[0][0] + rho_ab[3][3] + rho_ab[0][3] + rho_ab[3][0]) / 2
    q_Y = (rho_ab[0][0] + rho_ab[3][3] - rho_ab[0][3] - rho_ab[3][0]) / 2
    q_X = (rho_ab[1][1] + rho_ab[2][2] + rho_ab[1][2] + rho_ab[2][1]) / 2
    q_Z = (rho_ab[1][1] + rho_ab[2][2] - rho_ab[1][2] - rho_ab[2][1]) / 2
    # Check off-diagonal Bell terms are identically 0
    assert rho_ab[0][0] == rho_ab[3][3]
    assert rho_ab[1][1] == rho_ab[2][2]
    assert rho_ab[0][1] == 0 and rho_ab[0][2] == 0 and rho_ab[1][3] == 0 and rho_ab[2][3] == 0
    assert q_I >= 0 and q_X >= 0 and q_Y >= 0 and q_Z >= 0
    assert q_I + q_X + q_Y + q_Z == 1
    assert q_X + q_Y == p_u and q_Z + q_Y == p_u
    return q_I, q_X, q_Y, q_Z


def iv_matmul_bound(A_lo, A_hi, B_lo, B_hi):
    """
    Rigorous interval enclosure of A @ B for A in [A_lo, A_hi], B in [B_lo, B_hi]
    using midpoint-radius form and Higham's dot-product rounding error bound.
    """
    Am = 0.5 * (A_lo + A_hi)
    Ar = np.maximum(Am - A_lo, A_hi - Am)
    Bm = 0.5 * (B_lo + B_hi)
    Br = np.maximum(Bm - B_lo, B_hi - Bm)
    Ar = np.nextafter(np.nextafter(Ar, INF), INF)
    Br = np.nextafter(np.nextafter(Br, INF), INF)
    d = A_lo.shape[1]
    gamma = (d + 4) * EPS_CONSERVATIVE / (1.0 - (d + 4) * EPS_CONSERVATIVE)
    C_mid = Am @ Bm
    abs_Am = np.abs(Am)
    abs_Bm = np.abs(Bm)
    R = (1.0 + 2.0 * gamma) * (
        abs_Am @ Br + Ar @ abs_Bm + Ar @ Br + gamma * (abs_Am @ abs_Bm)
    ) + 1e-300
    return np.nextafter(C_mid - R, NINF), np.nextafter(C_mid + R, INF)


def cert_F_B_upper(n, p_frac, eta_fracs, w_fracs):
    """Exact Fraction + integer isqrt upper bound on Bob's Bhattacharyya affinity F_B."""
    q_fracs = [p_frac * (1 - e) + (1 - p_frac) * e for e in eta_fracs]
    combs = [math.comb(n, k) for k in range(n + 1)]
    L = len(eta_fracs)
    q_den = 1
    for q in q_fracs:
        q_den = math.lcm(q_den, q.denominator)
    w_den = 1
    for w in w_fracs:
        w_den = math.lcm(w_den, w.denominator)
    q_nums = [int(q * q_den) for q in q_fracs]
    w_nums = [int(w * w_den) for w in w_fracs]

    P0_num = [0] * (n + 1)
    for l in range(L):
        a = q_nums[l]
        b = q_den - a
        wn = w_nums[l]
        ap = [1] * (n + 1)
        bp = [1] * (n + 1)
        for k in range(1, n + 1):
            ap[k] = ap[k - 1] * a
            bp[k] = bp[k - 1] * b
        for k in range(n + 1):
            P0_num[k] += wn * ap[k] * bp[n - k]
    for k in range(n + 1):
        P0_num[k] *= combs[k]

    D_tot = w_den * (q_den ** n)
    assert sum(P0_num) == D_tot

    s_up = 0
    for k in range(n + 1):
        prod = P0_num[k] * P0_num[n - k]
        if prod > 0:
            r = math.isqrt(prod)
            if r * r < prod:
                r += 1
            assert r * r >= prod
            s_up += r

    fb_float = s_up / D_tot
    while Fraction(fb_float) < Fraction(s_up, D_tot):
        fb_float = math.nextafter(fb_float, INF)
    return fb_float


def cert_Q_E_lower(n, p_frac, eta_fracs, w_fracs):
    """
    Rigorous interval lower bound on Eve's quantum affinity Q_E = Tr(sqrt(rho_0) sqrt(rho_1))
    at q_Y = p^2 using exact Dicke-basis Cholesky factorization L L^T + Powers-Stormer.
    """
    logf_lo = np.zeros(n + 2, dtype=np.float64)
    logf_hi = np.zeros(n + 2, dtype=np.float64)
    for k in range(1, n + 2):
        lk = math.log(k)
        lk_lo = math.nextafter(math.nextafter(lk, NINF), NINF)
        lk_hi = math.nextafter(math.nextafter(lk, INF), INF)
        logf_lo[k] = math.nextafter(logf_lo[k - 1] + lk_lo, NINF)
        logf_hi[k] = math.nextafter(logf_hi[k - 1] + lk_hi, INF)

    def log_mult_iv(two_j):
        r_idx = (n - two_j) // 2
        lt = math.log(two_j + 1)
        lt_lo = math.nextafter(math.nextafter(lt, NINF), NINF)
        lt_hi = math.nextafter(math.nextafter(lt, INF), INF)
        nr1 = n - r_idx + 1
        lo = math.nextafter(
            math.nextafter(math.nextafter(logf_lo[n] + lt_lo, NINF) - logf_hi[r_idx], NINF)
            - logf_hi[nr1],
            NINF,
        )
        hi = math.nextafter(
            math.nextafter(math.nextafter(logf_hi[n] + lt_hi, INF) - logf_lo[r_idx], INF)
            - logf_lo[nr1],
            INF,
        )
        return lo, hi

    def scalar_log_iv(frac_val):
        f = float(frac_val)
        f_lo = f
        f_hi = f
        while Fraction(f_lo) > frac_val:
            f_lo = math.nextafter(f_lo, NINF)
        while Fraction(f_hi) < frac_val:
            f_hi = math.nextafter(f_hi, INF)
        return (
            math.nextafter(math.nextafter(math.log(f_lo), NINF), NINF),
            math.nextafter(math.nextafter(math.log(f_hi), INF), INF),
        )

    log_a_lo, log_a_hi = scalar_log_iv(1 - p_frac)
    log_p_over_1mp_lo, log_p_over_1mp_hi = scalar_log_iv(p_frac / (1 - p_frac))

    comp_params = []
    for w_f, e_f in zip(w_fracs, eta_fracs):
        lw_lo, lw_hi = scalar_log_iv(w_f)
        det_f = p_frac * (1 - p_frac) * 4 * e_f * (1 - e_f)
        ldet_lo, ldet_hi = scalar_log_iv(det_f)
        deta_f = p_frac * 4 * e_f * (1 - e_f)
        ldeta_lo, ldeta_hi = scalar_log_iv(deta_f)
        t_f = 1 - 2 * e_f
        sign_u = 1 if t_f > 0 else (-1 if t_f < 0 else 0)
        if sign_u != 0:
            lt_lo, lt_hi = scalar_log_iv(abs(t_f))
            lu_lo = math.nextafter(lt_lo + math.nextafter(0.5 * log_p_over_1mp_lo, NINF), NINF)
            lu_hi = math.nextafter(lt_hi + math.nextafter(0.5 * log_p_over_1mp_hi, INF), INF)
        else:
            lu_lo, lu_hi = NINF, NINF
        comp_params.append((lw_lo, lw_hi, ldet_lo, ldet_hi, ldeta_lo, ldeta_hi, sign_u, lu_lo, lu_hi))

    lam_f = float(1 - 2 * p_frac)
    Q_E_lo = 0.0
    tot_tr_lo = 0.0
    n_blocks = 0

    for two_j in range(n % 2, n + 1, 2):
        if abs(two_j - n * lam_f) > 5.5 * math.sqrt(n) + 15:
            continue
        lmu_lo, lmu_hi = log_mult_iv(two_j)
        n_pairs = (n - two_j) // 2
        m = two_j
        dim = m + 1

        r_idx_arr = np.arange(dim)[:, None]
        k_idx_arr = np.arange(dim)[None, :]
        mask_rk = k_idx_arr <= r_idx_arr
        rk_diff = np.where(mask_rk, r_idx_arr - k_idx_arr, 0)

        # Conservative cancellation-safe rounding margin for 4 logf additions/subtractions
        lc_margin = 16.0 * EPS_CONSERVATIVE * (float(logf_hi[m]) + 1.0)
        lc_lo = np.where(
            mask_rk,
            0.5 * (
                logf_lo[r_idx_arr] + logf_lo[m - k_idx_arr]
                - logf_hi[k_idx_arr] - 2.0 * logf_hi[rk_diff] - logf_hi[m - r_idx_arr]
                - lc_margin
            ),
            0.0,
        )
        lc_hi = np.where(
            mask_rk,
            0.5 * (
                logf_hi[r_idx_arr] + logf_hi[m - k_idx_arr]
                - logf_lo[k_idx_arr] - 2.0 * logf_lo[rk_diff] - logf_lo[m - r_idx_arr]
                + lc_margin
            ),
            0.0,
        )

        A_lo = np.zeros((dim, dim), dtype=np.float64)
        A_hi = np.zeros((dim, dim), dtype=np.float64)
        k_arr = np.arange(dim, dtype=np.float64)

        for (lw_lo, lw_hi, ldet_lo, ldet_hi, ldeta_lo, ldeta_hi, sign_u, lu_lo, lu_hi) in comp_params:
            pref_scale = abs(lw_lo) + abs(lmu_hi) + n_pairs * abs(ldet_lo) + 1.0
            lpref_lo = 0.5 * (lw_lo + lmu_lo + n_pairs * ldet_lo - 16.0 * EPS_CONSERVATIVE * pref_scale)
            lpref_hi = 0.5 * (lw_hi + lmu_hi + n_pairs * ldet_hi + 16.0 * EPS_CONSERVATIVE * pref_scale)

            col_scale = abs(lpref_hi) + m * (abs(ldeta_lo) + abs(log_a_lo)) + 1.0
            col_lo = lpref_lo + 0.5 * (k_arr * ldeta_lo + (m - k_arr) * log_a_lo) - 16.0 * EPS_CONSERVATIVE * col_scale
            col_hi = lpref_hi + 0.5 * (k_arr * ldeta_hi + (m - k_arr) * log_a_hi) + 16.0 * EPS_CONSERVATIVE * col_scale

            if sign_u == 0:
                diag_lo = np.exp(col_lo) * (1.0 - 4.0 * EPS_CONSERVATIVE)
                diag_hi = np.exp(col_hi) * (1.0 + 4.0 * EPS_CONSERVATIVE)
                d2_lo = np.nextafter(diag_lo * diag_lo, NINF)
                d2_hi = np.nextafter(diag_hi * diag_hi, INF)
                idx = np.arange(dim)
                A_lo[idx, idx] = np.nextafter(A_lo[idx, idx] + d2_lo, NINF)
                A_hi[idx, idx] = np.nextafter(A_hi[idx, idx] + d2_hi, INF)
                continue

            log_scale = float(logf_hi[m]) + col_scale + m * abs(lu_lo) + 1.0
            log_L_lo = lc_lo + col_lo[None, :] + rk_diff * lu_lo - 16.0 * EPS_CONSERVATIVE * log_scale
            log_L_hi = lc_hi + col_hi[None, :] + rk_diff * lu_hi + 16.0 * EPS_CONSERVATIVE * log_scale

            mag_lo = np.where(
                mask_rk & (log_L_lo > -700.0),
                np.exp(np.maximum(log_L_lo, -700.0)) * (1.0 - 4.0 * EPS_CONSERVATIVE),
                0.0,
            )
            mag_hi = np.where(
                mask_rk & (log_L_hi > -700.0),
                np.exp(np.maximum(log_L_hi, -700.0)) * (1.0 + 4.0 * EPS_CONSERVATIVE),
                np.where(mask_rk, 1e-300, 0.0),
            )

            if sign_u == 1:
                L_lo, L_hi = mag_lo, mag_hi
            else:
                sgn = np.where((rk_diff & 1) == 0, 1.0, -1.0)
                L_lo = np.where(sgn > 0, mag_lo, -mag_hi)
                L_hi = np.where(sgn > 0, mag_hi, -mag_lo)

            P_lo, P_hi = iv_matmul_bound(L_lo, L_hi, L_lo.T, L_hi.T)
            A_lo = np.nextafter(A_lo + P_lo, NINF)
            A_hi = np.nextafter(A_hi + P_hi, INF)

        tr_lo = float(np.sum(np.diag(A_lo)))
        if tr_lo < 1e-12:
            continue
        n_blocks += 1
        tot_tr_lo += tr_lo

        # Define exact PSD witness S := G @ G.T (automatically PSD without Cholesky!)
        A_mid = 0.5 * (A_lo + A_hi)
        A_mid = 0.5 * (A_mid + A_mid.T)
        ev, vec = np.linalg.eigh(A_mid)
        G = vec * (np.maximum(ev, 0.0) ** 0.25)

        S_lo, S_hi = iv_matmul_bound(G, G, G.T, G.T)
        S2_lo, S2_hi = iv_matmul_bound(S_lo, S_hi, S_lo, S_hi)

        # Residual E = A - S^2
        E_abs = np.maximum(
            np.abs(np.nextafter(A_lo - S2_hi, NINF)),
            np.abs(np.nextafter(A_hi - S2_lo, INF)),
        )
        sum_scale = 1.0 + (dim * dim + 4) * EPS_CONSERVATIVE
        E_sq_sum = float(np.sum(np.nextafter(E_abs * E_abs, INF))) * sum_scale
        E_F = math.nextafter(math.sqrt(E_sq_sum), INF)

        # Powers-Stormer: ||sqrt(A) - S||_F^2 <= ||A - S^2||_1 <= sqrt(dim) * ||A - S^2||_F
        rt_dim = math.nextafter(math.sqrt(dim), INF)
        delta_F_sq = math.nextafter(rt_dim * E_F, INF)
        delta_F = math.nextafter(math.sqrt(delta_F_sq), INF)

        S_abs_hi = np.maximum(np.abs(S_lo), np.abs(S_hi))
        S_sq_sum = float(np.sum(np.nextafter(S_abs_hi * S_abs_hi, INF))) * sum_scale
        S_F = math.nextafter(math.sqrt(S_sq_sum), INF)

        # Lower bound on Tr(S Z S Z) = sum_{r, c} (-1)^{r+c} S[r, c]^2
        signs = np.where((np.arange(dim) & 1) == 0, 1.0, -1.0)
        sgn_mat = np.outer(signs, signs)
        S2_el_lo = np.where(
            (S_lo <= 0.0) & (S_hi >= 0.0),
            0.0,
            np.nextafter(np.minimum(S_lo * S_lo, S_hi * S_hi), NINF),
        )
        S2_el_hi = np.nextafter(np.maximum(S_lo * S_lo, S_hi * S_hi), INF)
        pos_sum = float(np.sum(np.where(sgn_mat > 0, S2_el_lo, 0.0))) * (1.0 - (dim * dim + 4) * EPS_CONSERVATIVE)
        neg_sum = float(np.sum(np.where(sgn_mat < 0, S2_el_hi, 0.0))) * sum_scale
        tr_SZSZ_lo = math.nextafter(pos_sum - neg_sum, NINF)

        err_j = math.nextafter(math.nextafter(2.0 * delta_F * S_F, INF) + delta_F_sq, INF)
        q_j_lo = math.nextafter(tr_SZSZ_lo - err_j, NINF)
        if q_j_lo > 0.0:
            Q_E_lo = math.nextafter(Q_E_lo + q_j_lo, NINF)

    return Q_E_lo, tot_tr_lo, n_blocks


def main():
    t0 = time.time()
    p_lo = Fraction(1327, 10000)
    p_hi = Fraction(146447, 1000000)

    # 1. Exact rational upper bound via symmetric extension
    verify_upper_bound_symmetric_extension(p_hi)

    # 2. Rigorous interval lower bound via correlated preprocessing (n = 250, 15-pt rational mixture)
    n = 250
    a = 2.5
    s = 2.1
    L = 15
    zs = np.linspace(-3.2, 3.2, L)
    wts_f = np.exp(-0.5 * zs * zs)
    wts_f /= np.sum(wts_f)
    w_ints = [max(1, int(round(w * 10**6))) for w in wts_f]
    w_sum = sum(w_ints)
    w_fracs = [Fraction(wi, w_sum) for wi in w_ints]
    eta_fracs = [
        Fraction(int(round((0.5 - (a + s * z) / (2.0 * math.sqrt(n))) * 10**6)), 10**6)
        for z in zs
    ]
    assert sum(w_fracs) == 1
    assert all(0 < e < 1 for e in eta_fracs)

    fb_up = cert_F_B_upper(n, p_lo, eta_fracs, w_fracs)
    qe_lo, tr_lo, nb = cert_Q_E_lower(n, p_lo, eta_fracs, w_fracs)
    assert qe_lo > fb_up, f"Certification failed: Q_E_lo={qe_lo} <= F_B_up={fb_up}"

    print(
        json.dumps(
            {
                "interval": [f"{p_lo.numerator}/{p_lo.denominator}", f"{p_hi.numerator}/{p_hi.denominator}"],
                "n_inner": n,
                "n_mixture": L,
                "active_schur_blocks": nb,
                "trace_covered_lower": round(tr_lo, 9),
                "F_B_upper": fb_up,
                "Q_E_lower": qe_lo,
                "certified_margin": qe_lo - fb_up,
                "elapsed_sec": round(time.time() - t0, 2),
            }
        )
    )


if __name__ == "__main__":
    main()
