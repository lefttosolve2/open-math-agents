#!/usr/bin/env python3
"""
Certified enclosure for the ground-state energy per site e_0 of the spin-1/2
nearest-neighbour Heisenberg antiferromagnet on the triangular lattice.

Lower bound (e_0 >= a):
  Exact space-group-averaged dual cluster bound on the 12-site 3x4 parallelogram C:
    H_dual = H_0 + sum_m (O^(m)_{S0} (x) I - (g_m O^(m))_{S1} (x) I),
  where H_0 has uniform weight 1/|E_d(C)| on each of the 3 bond directions d in
  {(1,0), (0,1), (1,-1)} and each g_m in D_6 x| Z^2 is a lattice isometry mapping
  subcluster S0 onto S1 inside C. Averaging over the finite space group G_L of the
  periodic LxL torus (L >= 5) cancels every difference term identically, yielding
    (1/L^2) H_L = (1/|G_L|) sum_{g in G_L} g(H_dual) >= lambda_min(H_dual) * I.
  After finding real symmetric Sz-conserving dual operators O^(m) via smooth softmin
  ascent, we quantize O^(m) to exact rationals (denominator Q_O = 288 * 1024) and
  certify lambda_min(H_dual) >= a across ALL 13 Sz sectors (k = 0..12) using exact
  split-int64 Cholesky factorization and Gershgorin's circle theorem (zero floating-
  point trust in the final certificate).

Upper bound (e_0 <= b):
  Exact Rayleigh quotient of an integer vector |psi> on the open 3x4 (12-site)
  parallelogram, evaluated in exact Python integer arithmetic. Tiling Lambda_L
  (L a multiple of 12) by disjoint copies of C in the SU(2)-twirled state rho_C
  gives zero inter-cluster bond energy and exact energy <psi|H_open|psi> / (12 <psi|psi>).
"""

from fractions import Fraction
from itertools import combinations
import json
import math
import numpy as np


def build_sz_sectors(n):
    secs = {}
    for n_up in range(n + 1):
        st = []
        mp = {}
        for comb in combinations(range(n), n_up):
            m = 0
            for b in comb:
                m |= (1 << b)
            mp[m] = len(st)
            st.append(m)
        secs[n_up] = (st, mp)
    return secs


def build_spinflip_perm(n, secs):
    full = (1 << n) - 1
    perms = {}
    for k in range(n + 1):
        st_k, _ = secs[k]
        _, mp_nk = secs[n - k]
        perms[k] = np.array([mp_nk[full ^ s] for s in st_k], dtype=np.int32)
    return perms


def precompute_lift_map(n, secs_full, sub_sites, secs_sub, max_k_full):
    rest_sites = [i for i in range(n) if i not in sub_sites]
    lift_groups = {}
    for n_up in range(max_k_full + 1):
        st_full, _ = secs_full[n_up]
        by_k_rest = {}
        for idx_f, s in enumerate(st_full):
            s_sub = 0
            k_sub = 0
            for pos, site in enumerate(sub_sites):
                if (s >> site) & 1:
                    s_sub |= (1 << pos)
                    k_sub += 1
            s_rest = 0
            for pos, site in enumerate(rest_sites):
                if (s >> site) & 1:
                    s_rest |= (1 << pos)
            by_k_rest.setdefault((k_sub, s_rest), []).append((s_sub, idx_f))
        for (k_sub, s_rest), pairs in by_k_rest.items():
            _, mp_sub = secs_sub[k_sub]
            arr = np.empty(len(mp_sub), dtype=np.int32)
            for s_sub, idx_f in pairs:
                arr[mp_sub[s_sub]] = idx_f
            lift_groups.setdefault((n_up, k_sub), []).append(arr)
    for key in lift_groups:
        lift_groups[key] = np.array(lift_groups[key], dtype=np.int32)
    return lift_groups


def apply_r60(x, y):
    return (-y, x + y)


def apply_ref(x, y):
    return (y, x)


def verify_isometry(coords, s0, s1):
    """Verify that s0 -> s1 preserves all pairwise triangular-lattice graph distances (NN edges)."""
    nn = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
    assert len(s0) == len(s1) and len(set(s0)) == len(s0) and len(set(s1)) == len(s1)
    for a in range(len(s0)):
        for b in range(a + 1, len(s0)):
            d0 = (coords[s0[b]][0] - coords[s0[a]][0], coords[s0[b]][1] - coords[s0[a]][1])
            d1 = (coords[s1[b]][0] - coords[s1[a]][0], coords[s1[b]][1] - coords[s1[a]][1])
            assert (d0 in nn) == (d1 in nn), "Subcluster map is not a lattice isometry!"


def exact_split_LLT(L_int):
    """
    Compute L_int @ L_int.T in 100% exact int64 arithmetic using 11-bit splitting,
    with explicit overflow assertion.
    For Q_L = 2^22 = 4194304 and |L_ij| <= 4, |L_int| <= 2^24.
    Split L_int = L_hi * 2^12 + L_lo with |L_lo| < 2^12 and |L_hi| <= 2^12:
      max |P_hh|, |P_hl|, |P_ll| <= dim * 2^24 <= 924 * 1.68e7 ~ 1.55e10 << 2^62.
    """
    dim = L_int.shape[0]
    SHIFT = 12
    MASK = (1 << SHIFT) - 1
    L_lo = L_int & MASK
    L_hi = L_int >> SHIFT
    max_hi = int(np.max(np.abs(L_hi)))
    max_lo = int(np.max(np.abs(L_lo)))
    assert dim * max_hi * max_hi < (1 << 60), "int64 overflow risk in P_hh"
    assert dim * max_hi * max_lo < (1 << 60), "int64 overflow risk in P_hl"
    assert dim * max_lo * max_lo < (1 << 60), "int64 overflow risk in P_ll"
    P_hh = L_hi @ L_hi.T
    P_hl = L_hi @ L_lo.T
    P_ll = L_lo @ L_lo.T
    # Check final reassembly fits in int64:
    max_hh = int(np.max(np.abs(P_hh)))
    assert (max_hh << (2 * SHIFT)) < (1 << 60), "int64 overflow risk in reassembly"
    return (P_hh << (2 * SHIFT)) + ((P_hl + P_hl.T) << SHIFT) + P_ll


def compute_certified_lower_bound():
    Lx, Ly = 3, 4
    n = Lx * Ly
    half = n // 2
    coords = [(x, y) for x in range(Lx) for y in range(Ly)]
    c2i = {c: i for i, c in enumerate(coords)}
    secs_full = build_sz_sectors(n)

    # Translation subclusters (all 3 triangular-lattice directions)
    A0 = [c2i[(x, y)] for x in range(Lx) for y in range(Ly - 1)]
    A1 = [c2i[(x, y + 1)] for x in range(Lx) for y in range(Ly - 1)]
    B0 = [c2i[(x, y)] for x in range(Lx - 1) for y in range(Ly)]
    B1 = [c2i[(x + 1, y)] for x in range(Lx - 1) for y in range(Ly)]
    C0 = [c2i[(x, y)] for x in range(Lx - 1) for y in range(1, Ly)]
    C1 = [c2i[(x + 1, y - 1)] for x in range(Lx - 1) for y in range(1, Ly)]

    # Non-redundant D6 rotation/reflection subclusters inside 3x4 (Ref0, Rot60, Rot120)
    subs = [("A", A0, A1), ("B", B0, B1), ("C", C0, C1)]
    for label, do_ref, rot in [("Ref0", True, 0), ("Rot60", False, 1), ("Rot120", False, 2)]:
        best = ([], [])
        for sx in range(-6, 7):
            for sy in range(-6, 7):
                s0, s1 = [], []
                for (x, y) in coords:
                    rx, ry = (x, y)
                    if do_ref:
                        rx, ry = apply_ref(rx, ry)
                    for _ in range(rot):
                        rx, ry = apply_r60(rx, ry)
                    if (rx + sx, ry + sy) in c2i:
                        s0.append(c2i[(x, y)])
                        s1.append(c2i[(rx + sx, ry + sy)])
                if len(s0) > len(best[0]):
                    best = (s0, s1)
        subs.append((label, best[0], best[1]))

    # Verify every subcluster map is an exact triangular-lattice isometry
    for _, s0, s1 in subs:
        verify_isometry(coords, s0, s1)

    sub_info = {}
    for name, s0, s1 in subs:
        m = len(s0)
        secs_s = build_sz_sectors(m)
        sf_perm = build_spinflip_perm(m, secs_s)
        # Precompute lift maps for ALL 13 sectors (0..n) for full exact certification!
        l0_all = precompute_lift_map(n, secs_full, s0, secs_s, n)
        l1_all = precompute_lift_map(n, secs_full, s1, secs_s, n)
        O_init = {k: np.zeros((len(secs_s[k][0]), len(secs_s[k][0])), dtype=np.float64) for k in range(m + 1)}
        sub_info[name] = (m, secs_s, sf_perm, l0_all, l1_all, O_init)

    # Build exact integer H0_int (denominator H0_DEN = 288) for ALL 13 sectors (0..n)
    # Direction counts in 3x4: d1=(1,0) -> 8 bonds, d2=(0,1) -> 9 bonds, d3=(1,-1) -> 6 bonds.
    # 4 * lcm(8, 9, 6) = 4 * 72 = 288.
    nn_dirs = [(1, 0), (0, 1), (1, -1)]
    H0_DEN = 288
    H0 = {k: np.zeros((len(secs_full[k][0]), len(secs_full[k][0])), dtype=np.float64) for k in range(n + 1)}
    H0_int = {k: np.zeros((len(secs_full[k][0]), len(secs_full[k][0])), dtype=np.int64) for k in range(n + 1)}
    for (dx, dy) in nn_dirs:
        bonds = [(c2i[(x, y)], c2i[(x + dx, y + dy)]) for (x, y) in coords if (x + dx, y + dy) in c2i]
        nb = len(bonds)
        assert H0_DEN % (4 * nb) == 0
        c_diag = H0_DEN // (4 * nb)
        c_off = H0_DEN // (2 * nb)
        w = 1.0 / nb
        for k in range(n + 1):
            st, mp = secs_full[k]
            Hk = H0[k]
            Hki = H0_int[k]
            for (i, j) in bonds:
                bi, bj = 1 << i, 1 << j
                for idx_s, s in enumerate(st):
                    if ((s & bi) != 0) == ((s & bj) != 0):
                        Hk[idx_s, idx_s] += 0.25 * w
                        Hki[idx_s, idx_s] += c_diag
                    else:
                        Hk[idx_s, idx_s] -= 0.25 * w
                        Hk[idx_s, mp[s ^ bi ^ bj]] += 0.5 * w
                        Hki[idx_s, idx_s] -= c_diag
                        Hki[idx_s, mp[s ^ bi ^ bj]] += c_off

    def symmetrize_spinflip(Od):
        res = {}
        for name, mats in Od.items():
            m, _, sf_perm, _, _, _ = sub_info[name]
            out = {}
            for k in range(m + 1):
                if k <= m - k:
                    p = sf_perm[k]
                    M_sym = 0.5 * (mats[k] + mats[m - k][np.ix_(p, p)])
                    M_sym = 0.5 * (M_sym + M_sym.T)
                    out[k] = M_sym
                    if k < m - k:
                        inv_p = np.empty_like(p)
                        inv_p[p] = np.arange(len(p))
                        out[m - k] = M_sym[np.ix_(inv_p, inv_p)]
            res[name] = out
        return res

    def eval_and_grad(Od, beta):
        evals_d, evecs_d = {}, {}
        lam = 1e9
        for k in range(half + 1):
            Hk = H0[k].copy()
            for name, (m, _, _, l0, l1, _) in sub_info.items():
                mats = Od[name]
                for k_sub in range(m + 1):
                    if (k, k_sub) in l0:
                        mat = mats[k_sub]
                        for idx_arr in l0[(k, k_sub)]:
                            Hk[np.ix_(idx_arr, idx_arr)] += mat
                    if (k, k_sub) in l1:
                        mat = mats[k_sub]
                        for idx_arr in l1[(k, k_sub)]:
                            Hk[np.ix_(idx_arr, idx_arr)] -= mat
            ev, vc = np.linalg.eigh(Hk)
            evals_d[k] = ev
            evecs_d[k] = vc
            if ev[0] < lam:
                lam = ev[0]
        Zsum = 0.0
        w_d = {}
        for k in range(half + 1):
            mult = 2.0 if k < half else 1.0
            wk = mult * np.exp(-beta * (evals_d[k] - lam))
            w_d[k] = wk
            Zsum += np.sum(wk)
        softmin = lam - math.log(Zsum) / beta
        g_raw = {name: {ks: np.zeros_like(Od[name][ks]) for ks in range(sub_info[name][0] + 1)} for name in sub_info}
        for k in range(half + 1):
            wk = w_d[k] / Zsum
            mk = wk > 1e-13
            if not np.any(mk):
                continue
            Vk = evecs_d[k][:, mk]
            rhok = (Vk * wk[mk]) @ Vk.T
            for name, (m, _, _, l0, l1, _) in sub_info.items():
                gM = g_raw[name]
                for k_sub in range(m + 1):
                    if (k, k_sub) in l0:
                        for idx_arr in l0[(k, k_sub)]:
                            gM[k_sub] += rhok[np.ix_(idx_arr, idx_arr)]
                    if (k, k_sub) in l1:
                        for idx_arr in l1[(k, k_sub)]:
                            gM[k_sub] -= rhok[np.ix_(idx_arr, idx_arr)]
        return softmin, lam, symmetrize_spinflip(g_raw)

    def dot_all(d1, d2):
        return sum(float(np.sum(d1[nm][k] * d2[nm][k])) for nm in d1 for k in d1[nm])

    def add_all(d1, d2, alpha):
        return {nm: {k: d1[nm][k] + alpha * d2[nm][k] for k in d1[nm]} for nm in d1}

    def sub_all(d1, d2):
        return {nm: {k: d1[nm][k] - d2[nm][k] for k in d1[nm]} for nm in d1}

    # Deterministic Barzilai-Borwein smooth softmin ascent (cold start from O = 0)
    O_dict = {name: sub_info[name][5] for name in sub_info}
    best_lam = -1.0
    best_O = O_dict
    for beta, max_it in [(30.0, 45), (150.0, 60), (600.0, 70), (2500.0, 75), (10000.0, 65)]:
        val, lam, g = eval_and_grad(O_dict, beta)
        if lam > best_lam:
            best_lam = lam
            best_O = O_dict
        step_size = 1.0
        prev_O, prev_g = None, None
        for _ in range(max_it):
            gn2 = dot_all(g, g)
            if gn2 < 1e-14:
                break
            if prev_O is not None:
                s = sub_all(O_dict, prev_O)
                y = sub_all(g, prev_g)
                sy = dot_all(s, y)
                ss = dot_all(s, s)
                if sy < -1e-15:
                    step_size = min(max(-ss / sy, 1e-4), 10.0)
            alpha = step_size
            accepted = False
            for _ in range(10):
                O_n = add_all(O_dict, g, alpha)
                v_n, lam_n, g_n = eval_and_grad(O_n, beta)
                if v_n >= val + 1e-4 * alpha * gn2:
                    prev_O, prev_g = O_dict, g
                    O_dict, val, lam, g = O_n, v_n, lam_n, g_n
                    if lam > best_lam:
                        best_lam = lam
                        best_O = O_dict
                    accepted = True
                    break
                alpha *= 0.4
            if not accepted:
                break

    # === 100% EXACT SPLIT-INT64 CHOLESKY + GERSHGORIN CERTIFICATION ===
    # Quantize best_O to exact integers with denominator Q_O = 288 * 1024 = 294912.
    # Use Cholesky factor quantization Q_L = 2^22 = 4194304 (Q_L^2 = 2^44).
    # Common denominator of R = (H_dual - a*I) - L_int L_int^T / Q_L^2 is SCALE_H = 288 * 2^44.
    Q_O = H0_DEN * 1024
    Q_L = 1 << 22
    MULT_HO = (Q_L * Q_L) // 1024  # 2^34, exact integer
    SCALE_H = H0_DEN * (Q_L * Q_L)

    O_int = {}
    for name, (m, _, sf_perm, _, _, _) in sub_info.items():
        mats = best_O[name]
        out = {}
        for k in range(m + 1):
            if k <= m - k:
                M_int = np.rint(mats[k] * Q_O).astype(np.int64)
                M_int = (M_int + M_int.T) // 2
                out[k] = M_int
                if k < m - k:
                    p = sf_perm[k]
                    inv_p = np.empty_like(p)
                    inv_p[p] = np.arange(len(p))
                    out[m - k] = M_int[np.ix_(inv_p, inv_p)]
        O_int[name] = out

    a_num = int(math.floor((best_lam - 1e-4) * Q_O))
    a_frac = Fraction(a_num, Q_O)

    worst_lower = Fraction(10, 1)
    # Certify ALL 13 Sz sectors directly (0..12) so no spin-flip symmetry claim is needed!
    for k in range(n + 1):
        H_q = H0_int[k].astype(np.int64) * 1024
        for name, (m, _, _, l0, l1, _) in sub_info.items():
            mats = O_int[name]
            for k_sub in range(m + 1):
                if (k, k_sub) in l0:
                    mat = mats[k_sub]
                    for idx_arr in l0[(k, k_sub)]:
                        H_q[np.ix_(idx_arr, idx_arr)] += mat
                if (k, k_sub) in l1:
                    mat = mats[k_sub]
                    for idx_arr in l1[(k, k_sub)]:
                        H_q[np.ix_(idx_arr, idx_arr)] -= mat
        assert np.array_equal(H_q, H_q.T), f"Block {k} not symmetric"
        A_q = H_q.copy()
        np.fill_diagonal(A_q, A_q.diagonal() - a_num)
        A_flt = A_q.astype(np.float64) / float(Q_O)
        L_flt = np.linalg.cholesky(A_flt)
        L_int = np.rint(L_flt * Q_L).astype(np.int64)
        LLT_exact = exact_split_LLT(L_int)
        # Check exact residual R_int = A_q * MULT_HO - LLT_exact * 288 in exact Python int per row!
        # (Using int64 after checking max entry < 2^60!)
        assert int(np.max(np.abs(A_q))) * MULT_HO < (1 << 60), "A_q scaling overflow"
        assert int(np.max(np.abs(LLT_exact))) * H0_DEN < (1 << 60), "LLT scaling overflow"
        R_int = A_q * MULT_HO - LLT_exact * H0_DEN
        # Exact row-sum L_inf norm (Gershgorin bound on spectral norm of R)
        max_row_sum = 0
        for row in R_int:
            rs = int(np.sum(np.abs(row)))
            if rs > max_row_sum:
                max_row_sum = rs
        bound_k = a_frac - Fraction(max_row_sum, SCALE_H)
        if bound_k < worst_lower:
            worst_lower = bound_k

    return worst_lower


def compute_certified_upper_bound():
    """
    Exact rational upper bound from the open 3x4 (12-site) parallelogram tiled over Lambda_L.
    Using an SU(2)-twirled product state, all inter-cluster bonds have zero expectation value,
    so e_0 <= <psi | H_open | psi> / (12 * <psi | psi>) for any nonzero vector |psi>.
    Evaluated in 100% exact Python integer arithmetic on a quantized ground state in Sz=0.
    """
    Lx, Ly = 3, 4
    n = Lx * Ly
    coords = [(x, y) for x in range(Lx) for y in range(Ly)]
    c2i = {c: i for i, c in enumerate(coords)}
    st, mp = build_sz_sectors(n)[n // 2]
    dim = len(st)

    # Build 4 * H_open in exact integers (since S_i . S_j has entries +-1/4, +1/2)
    nn_dirs = [(1, 0), (0, 1), (1, -1)]
    bonds = []
    for (dx, dy) in nn_dirs:
        for (x, y) in coords:
            if (x + dx, y + dy) in c2i:
                bonds.append((c2i[(x, y)], c2i[(x + dx, y + dy)]))

    H4_int = np.zeros((dim, dim), dtype=np.int64)
    for (i, j) in bonds:
        bi, bj = 1 << i, 1 << j
        for idx_s, s in enumerate(st):
            if ((s & bi) != 0) == ((s & bj) != 0):
                H4_int[idx_s, idx_s] += 1
            else:
                H4_int[idx_s, idx_s] -= 1
                H4_int[idx_s, mp[s ^ bi ^ bj]] += 2

    evals, evecs = np.linalg.eigh(H4_int.astype(np.float64))
    psi = np.rint(evecs[:, 0] * 100000).astype(np.int64)
    # Exact Python arbitrary-precision integer Rayleigh quotient:
    psi_list = [int(x) for x in psi]
    denom = sum(x * x for x in psi_list)
    assert denom > 0
    # Compute <psi | 4 H_open | psi> in exact Python int
    numer = 0
    for r in range(dim):
        pr = psi_list[r]
        if pr == 0:
            continue
        row = H4_int[r]
        nz = np.nonzero(row)[0]
        s_row = 0
        for c in nz:
            s_row += int(row[c]) * psi_list[int(c)]
        numer += pr * s_row
    # e_0 <= (numer / (4 * denom)) / n = numer / (4 * n * denom)
    return Fraction(numer, 4 * n * denom)


def main():
    lo = compute_certified_lower_bound()
    hi = compute_certified_upper_bound()
    assert lo < hi, f"Invalid interval: {lo} >= {hi}"
    # Output exact decimal strings (rounded outward by 1e-8 for readability while staying strictly valid)
    lo_dec = Fraction(math.floor(lo * 10**7), 10**7)
    hi_dec = Fraction(math.ceil(hi * 10**7), 10**7)
    assert lo_dec <= lo and hi <= hi_dec
    lo_str = f"{float(lo_dec):.7f}"
    hi_str = f"{float(hi_dec):.7f}"
    assert Fraction(lo_str) <= lo and hi <= Fraction(hi_str)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
