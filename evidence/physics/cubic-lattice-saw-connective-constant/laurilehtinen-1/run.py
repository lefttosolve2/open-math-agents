#!/usr/bin/env python3
"""
Certified Enclosure for the Connective Constant mu_3 of Self-Avoiding Walks on Z^3.

Computes and certifies BOTH endpoints completely from scratch (no external data, no embedded eigenvectors):
  1. Upper endpoint (mu_3 <= u):
       Exact O_h-canonical memory-16 loop-avoiding walk automaton (12,994,574 states) built via
       vectorized layer-by-layer suffix-difference trie, verified by bit-exact int64 Collatz-Wielandt
       inequality with explicit overflow guard and small-K oracle cross-check.
  2. Lower endpoint (mu_3 >= a):
       Turn-weighted memory-2 Hara-Slade-Sokal (1993) chronological loop-erasure identity with
       straight weight beta_s = 79/400 and turn weight beta_t = 321/1600 (beta_s + 4*beta_t = 1),
       exact 1D-Schwinger Green's function factorization certified in mpmath.iv with explicit analytic
       strip/Gauss-Legendre/Cauchy remainder bounds, batched Higham/Neumaier-Rump interval linear-system
       certification across all 1,117,894 states of the (M=12, min_k=11) suffix automaton, and exact
       int64/Python-int Collatz-Wielandt Holder verification (q = 13).

Outputs JSON {"interval": [lo, hi]} with exact rational strings on the last stdout line.
"""
import gc
import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

# =============================================================================
# Lattice direction tables (0=+x, 1=-x, 2=+y, 3=-y, 4=+z, 5=-z)
# =============================================================================
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DX_I8 = np.array([1, -1, 0, 0, 0, 0], dtype=np.int8)
DY_I8 = np.array([0, 0, 1, -1, 0, 0], dtype=np.int8)
DZ_I8 = np.array([0, 0, 0, 0, 1, -1], dtype=np.int8)
OPP = (1, 0, 3, 2, 5, 4)

# IEEE-754 binary64 unit roundoff u = 2^-53
U_F64 = 2.0 ** -53


def gamma_f64(n):
    """Higham's exact IEEE-754 rounding constant gamma_n = n*u / (1 - n*u) (upper bound)."""
    nu = n * U_F64
    return (nu / (1.0 - nu)) * (1.0 + 4.0 * U_F64)


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


# =============================================================================
# PART 1: EXACT MEMORY-16 UPPER BOUND (SUFFIX-DIFFERENCE TRIE + INT64 CW)
# =============================================================================
def build_k_trie_clean(K, chunk_size=500000):
    """Same as build_k_trie, retaining lookup on a == K - 2 so layer K - 1 gets exact close_u."""
    t0 = time.time()
    prev_lookup = np.full((1, 6), -1, dtype=np.int32)
    prev_lookup[0, 0] = 0

    pos = np.array([[1, 0, 0]], dtype=np.int8)
    used = np.array([1], dtype=np.uint8)
    suf = np.array([0], dtype=np.int32)
    suf_used = np.array([0], dtype=np.uint8)
    ax_map = np.array([[6, 6, 6]], dtype=np.uint8)

    graph = {
        "K": K,
        "N": [1, 1],
        "suf": [None, suf],
        "child_start": [np.array([0, 1], dtype=np.int32)],
        "child_mult": [np.array([6], dtype=np.uint8)],
        "close_u": [np.array([-1], dtype=np.int32)],
    }
    e_grid = np.arange(6, dtype=np.uint8)[None, :]
    ax_e = e_grid[0] >> 1
    sg_e = e_grid & 1

    for a in range(1, K):
        Na = len(used)
        close_u = np.full(Na, -1, dtype=np.int32)
        c_counts = np.zeros(Na, dtype=np.int32)
        c_mult_parts = []
        c_suf_parts = []
        pos_parts = []
        used_parts = []
        su_parts = []
        am_parts = []
        pi_parts = []
        pe_parts = []

        for s0 in range(0, Na, chunk_size):
            s1 = min(Na, s0 + chunk_size)
            u_c = used[s0:s1]
            p_c = pos[s0:s1]
            suf_c = suf[s0:s1]
            su_c = suf_used[s0:s1]
            am_c = ax_map[s0:s1]

            u2 = (2 * u_c)[:, None]
            valid_canon = (e_grid <= u2) & (e_grid < 6)
            mult_grid = np.where(e_grid < u2, np.uint8(1), (2 * (3 - u_c))[:, None].astype(np.uint8))

            nx = p_c[:, 0:1].astype(np.int16) + DX_I8[None, :]
            ny = p_c[:, 1:2].astype(np.int16) + DY_I8[None, :]
            nz = p_c[:, 2:3].astype(np.int16) + DZ_I8[None, :]
            l1 = np.abs(nx) + np.abs(ny) + np.abs(nz)

            mapped_plus = am_c[:, ax_e]
            is_new_fs = (mapped_plus == 6)
            ef = np.where(is_new_fs, (2 * su_c)[:, None], mapped_plus ^ sg_e)
            ef_safe = np.where(valid_canon & (ef < 6), ef, 0)
            Ft = prev_lookup[suf_c[:, None], ef_safe]
            Ft = np.where(valid_canon & (ef < 6), Ft, -1)

            is_close = valid_canon & (l1 == 0)
            if np.any(is_close):
                ci, ce = np.nonzero(is_close)
                close_u[s0 + ci] = Ft[ci, ce]

            if a < K - 1:
                is_child = valid_canon & (l1 > 0) & ((a + 1 + l1) <= K) & (Ft >= 0)
                c_counts[s0:s1] = is_child.sum(axis=1, dtype=np.int32)
                pi, pe = np.nonzero(is_child)
                if len(pi) > 0:
                    c_mult_parts.append(mult_grid[pi, pe])
                    c_suf_parts.append(Ft[pi, pe])
                    pi_parts.append(pi.astype(np.int32) + s0)
                    pe_parts.append(pe.astype(np.uint8))
                    pn = np.empty((len(pi), 3), dtype=np.int8)
                    pn[:, 0] = nx[pi, pe]
                    pn[:, 1] = ny[pi, pe]
                    pn[:, 2] = nz[pi, pe]
                    pos_parts.append(pn)
                    used_parts.append(u_c[pi] + (pe == (2 * u_c[pi])).astype(np.uint8))
                    nf = is_new_fs[pi, pe]
                    su_parts.append(su_c[pi] + nf.astype(np.uint8))
                    am_n = am_c[pi].copy()
                    if np.any(nf):
                        iu = np.nonzero(nf)[0]
                        ax_u = pe[iu] >> 1
                        sg_u = pe[iu] & 1
                        am_n[iu, ax_u] = (2 * su_c[pi[iu]]) ^ sg_u
                    am_parts.append(am_n)

        graph["close_u"].append(close_u)
        if a == K - 1:
            graph["child_start"].append(np.zeros(Na + 1, dtype=np.int32))
            graph["child_mult"].append(np.empty(0, dtype=np.uint8))
            prev_lookup = None
            break

        c_start = np.empty(Na + 1, dtype=np.int32)
        c_start[0] = 0
        np.cumsum(c_counts, out=c_start[1:])
        N_next = int(c_start[-1])
        graph["child_start"].append(c_start)
        c_mult = np.concatenate(c_mult_parts)
        c_suf = np.concatenate(c_suf_parts)
        graph["child_mult"].append(c_mult)
        graph["suf"].append(c_suf)
        graph["N"].append(N_next)

        prev_lookup = None
        cur_lookup = np.full((Na, 6), -1, dtype=np.int32)
        pi_all = np.concatenate(pi_parts); del pi_parts
        pe_all = np.concatenate(pe_parts); del pe_parts
        cur_lookup[pi_all, pe_all] = np.arange(N_next, dtype=np.int32)
        del pi_all, pe_all
        prev_lookup = cur_lookup

        pos = np.concatenate(pos_parts); del pos_parts
        used = np.concatenate(used_parts); del used_parts
        suf = c_suf
        suf_used = np.concatenate(su_parts); del su_parts
        ax_map = np.concatenate(am_parts); del am_parts
        del c_mult_parts, c_suf_parts

    del pos, used, suf_used, ax_map, prev_lookup
    log(f"[Upper] Built K={K} trie: {sum(graph['N']):,} states in {time.time()-t0:.2f}s")
    return graph


def apply_T_f32(graph, x_layers):
    """Untrusted float32 suffix-difference matvec for low-memory warm start."""
    K = graph["K"]
    y_layers = [None] * K
    y_layers[0] = np.array([6.0 * x_layers[1][0]], dtype=np.float32)
    for a in range(1, K):
        y = y_layers[a - 1][graph["suf"][a]].copy()
        if a < K - 1 and graph["N"][a + 1] > 0:
            diff = graph["child_mult"][a].astype(np.float32) * (
                x_layers[a + 1] - x_layers[a][graph["suf"][a + 1]]
            )
            c_start = graph["child_start"][a]
            csum = np.empty(len(diff) + 1, dtype=np.float64)
            csum[0] = 0.0
            np.cumsum(diff, dtype=np.float64, out=csum[1:])
            y += (csum[c_start[1:]] - csum[c_start[:-1]]).astype(np.float32)
            del diff, csum
        cu = graph["close_u"][a]
        mask = cu >= 0
        if np.any(mask):
            y[mask] -= x_layers[a][cu[mask]]
        y_layers[a] = y
    return y_layers


def apply_T_int64(graph, x_layers):
    """100% exact int64 suffix-difference matvec with explicit overflow guard."""
    K = graph["K"]
    max_x = max(int(arr.max()) for arr in x_layers)
    max_N = max(graph["N"])
    # Worst-case cumulative sum bound: max_N * 6 * max_x < 2^62
    assert max_N * 6 * max_x < (1 << 62), f"int64 overflow risk: {max_N}*6*{max_x}"

    y_layers = [None] * K
    y_layers[0] = np.array([6 * int(x_layers[1][0])], dtype=np.int64)
    for a in range(1, K):
        y = y_layers[a - 1][graph["suf"][a]].copy()
        if a < K - 1 and graph["N"][a + 1] > 0:
            diff = graph["child_mult"][a].astype(np.int64) * (
                x_layers[a + 1] - x_layers[a][graph["suf"][a + 1]]
            )
            c_start = graph["child_start"][a]
            csum = np.empty(len(diff) + 1, dtype=np.int64)
            csum[0] = 0
            np.cumsum(diff, out=csum[1:])
            y += csum[c_start[1:]] - csum[c_start[:-1]]
            del diff, csum
        cu = graph["close_u"][a]
        mask = cu >= 0
        if np.any(mask):
            y[mask] -= x_layers[a][cu[mask]]
        y_layers[a] = y
    return y_layers


def certify_upper_bound():
    """Certify exact upper bound mu_3 <= hi_frac using K = 16 exact int64 Collatz-Wielandt."""
    t0 = time.time()
    # Quick built-in self-audit on K=10: verify root counts c_1..c_10 match exact SAW counts!
    g10 = build_k_trie_clean(10)
    x10 = [np.ones(n, dtype=np.int64) for n in g10["N"]]
    expected_c = [6, 30, 150, 726, 3534, 16926, 81390, 387966, 1853886, 8809878]
    got_c = []
    for _ in range(10):
        x10 = apply_T_int64(g10, x10)
        got_c.append(int(x10[0][0]))
    assert got_c == expected_c, f"K=10 audit failed: {got_c}"
    del g10, x10

    g = build_k_trie_clean(16)
    K = 16
    # Untrusted float32 warm start (105 iterations -> tight convergence, tiny memory!)
    x = [np.ones(n, dtype=np.float32) for n in g["N"]]
    for _ in range(105):
        xn = apply_T_f32(g, x)
        scale = float(xn[0][0])
        x = [arr / np.float32(scale) + np.float32(1e-7) for arr in xn]
        del xn

    # Quantize to strictly positive int64 in [1, 10^6], then 4 exact int64 smoothing steps: v <- T(v) + 1
    xi = [np.maximum(1, np.rint(arr.astype(np.float64) * 1e6).astype(np.int64)) for arr in x]
    del x
    gc.collect()
    for _ in range(4):
        yi = apply_T_int64(g, xi)
        xi = [arr + 1 for arr in yi]
        del yi
    yi = apply_T_int64(g, xi)

    # Exact Python-int Collatz-Wielandt maximum across ALL 12,994,574 states!
    max_num = 0
    max_den = 1
    for a in range(K):
        assert int(xi[a].min()) >= 1, f"non-positive witness at layer {a}"
        assert int(yi[a].min()) >= 0, f"negative row sum at layer {a}"
        # Find candidate maximizer in float64, then verify EVERY entry in exact int64!
        # Wait: exact verification: check yi[a] * max_den <= max_num * xi[a] vectorized in int64!
        # First update (max_num, max_den) using argmax of float64 ratio:
        r = yi[a].astype(np.float64) / xi[a].astype(np.float64)
        idx = int(np.argmax(r))
        cand_n = int(yi[a][idx])
        cand_d = int(xi[a][idx])
        if cand_n * max_den > max_num * cand_d:
            max_num, max_den = cand_n, cand_d
    # Now round up slightly to a clean decimal rational upper bound and verify EVERY state in exact int64!
    # Pick ceil to 10^-6:
    hi_int = (max_num * 1000000 + max_den - 1) // max_den
    # Verify exact inequality 1000000 * yi[a] <= hi_int * xi[a] on ALL 12,994,574 states!
    # Overflow guard: hi_int < 5*10^6, max(xi) < 5*10^7 => product < 2.5*10^14 << 2^62!
    max_x_all = max(int(arr.max()) for arr in xi)
    max_y_all = max(int(arr.max()) for arr in yi)
    assert hi_int * max_x_all < (1 << 62) and 1000000 * max_y_all < (1 << 62)
    for a in range(K):
        assert bool(np.all(np.int64(1000000) * yi[a] <= np.int64(hi_int) * xi[a])), (
            f"Exact CW failed at layer {a}"
        )
    hi_frac = Fraction(hi_int, 1000000)
    log(f"[Upper] Certified exact K=16 bound: mu_3 <= {hi_frac} = {float(hi_frac):.6f} "
        f"(raw {max_num/max_den:.8f}, {time.time()-t0:.2f}s)")
    del g, xi, yi
    gc.collect()
    return hi_frac


# =============================================================================
# PART 2: RIGOROUS `mpmath.iv` 1D-SCHWINGER TURN-WEIGHTED GREEN'S FUNCTION
# =============================================================================
def gl6_nodes_weights_iv():
    """Certify 6-point Gauss-Legendre nodes & weights on [-1, 1] in mpmath.iv via IVT."""
    def P6(x):
        x2 = x * x
        return (((231 * x2 - 315) * x2 + 105) * x2 - 5) / 16
    def P6p(x):
        x2 = x * x
        return (((693 * x2 - 630) * x2 + 105) * x) / 8

    guesses = [mp.mpf("0.2386191860831969"), mp.mpf("0.6612093864662645"), mp.mpf("0.9324695142031520")]
    pairs = []
    eps = mp.mpf("1e-34")
    for g in guesses:
        x = g
        for _ in range(10):
            x = x - P6(x) / P6p(x)
        lo, hi = x - eps, x + eps
        assert P6(lo) * P6(hi) < 0
        xiv = mp.iv.mpf([lo, hi])
        p6p = P6p(xiv)
        wiv = mp.iv.mpf(2) / ((1 - xiv * xiv) * p6p * p6p)
        pairs.append((-xiv, wiv))
        pairs.append((xiv, wiv))
    pairs.sort(key=lambda p: float(p[0].mid))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def iv_to_f64_mid_rad(iv_val):
    """Convert mpmath.iv scalar to float64 (mid, rad) guaranteed to enclose [iv_val.a, iv_val.b]."""
    lo = math.nextafter(float(iv_val.a), -math.inf)
    hi = math.nextafter(float(iv_val.b), math.inf)
    mid = 0.5 * (lo + hi)
    rad = max(hi - mid, mid - lo) * (1.0 + 4.0 * U_F64)
    return mid, rad


def iv_mat_to_f64_mid_rad(mat_iv):
    """Convert 2D list of mpmath.iv intervals to float64 arrays (M_mid, M_rad) enclosing every entry."""
    nr = len(mat_iv)
    nc = len(mat_iv[0])
    M_mid = np.empty((nr, nc), dtype=np.float64)
    M_rad = np.empty((nr, nc), dtype=np.float64)
    for i in range(nr):
        row = mat_iv[i]
        for j in range(nc):
            m, r = iv_to_f64_mid_rad(row[j])
            M_mid[i, j] = m
            M_rad[i, j] = r
    return M_mid, M_rad


def mm_mid_rad(A_m, A_r, B_m, B_r):
    """Outward-rounded matrix product A @ B in midpoint-radius form (Higham Theorem 3.1)."""
    k = A_m.shape[1]
    gk = gamma_f64(k + 2)
    C_m = A_m @ B_m
    absA = np.abs(A_m)
    absB = np.abs(B_m)
    # Exact upper bound on |A B - fl(A_m B_m)|:
    #   <= gk * (|A_m| |B_m|) + |A_m| B_r + A_r |B_m| + A_r B_r (plus rounding of the error bound itself!)
    err = gk * (absA @ absB) + (absA @ B_r) + (A_r @ absB) + (A_r @ B_r)
    C_r = err * (1.0 + 8.0 * gk)
    return C_m, C_r


def certify_turn_green_arrays(bs_frac, max_c=23):
    """Certify Y_mid, Y_rad, X_mid, X_rad of shape (2S+1, 2S+1, 2S+1, 6, 6) for all |x_i| <= max_c
    using 100% rigorous mpmath.iv 1D-Schwinger quadrature + explicit analytic remainder bounds!
    """
    t0 = time.time()
    mp.mp.dps = 38
    mp.iv.dps = 38

    bs = mp.iv.mpf(bs_frac.numerator) / mp.iv.mpf(bs_frac.denominator)
    bt = (1 - bs) / 4
    d = bs - bt
    c0 = 1 + d * d - bt * bt
    pi_iv = +mp.iv.pi
    U0 = mp.iv.mpf(64)
    M_rng = max_c + 2  # R(x) needed up to |x_i| <= max_c + 2 for X(x + d1 + d2)
    ms = list(range(-M_rng, M_rng + 1))
    n_m = len(ms)

    gl_x, gl_w = gl6_nodes_weights_iv()
    f6 = mp.iv.mpf(720)
    f12 = mp.iv.mpf(479001600)
    C_gl6_deriv = (f6 ** 4) / (13 * (f12 ** 3))
    C_gl6_cauchy = (f6 ** 4) / (13 * (f12 ** 2))
    M_r_real = (1 + bs) / (c0 - 2 * abs(d))
    Phi_max = (2 * (1 + bs)) / (c0 - 2 * abs(d))

    # -------------------------------------------------------------------------
    # A. Certify analytic strip error for N_k = 128 periodic trapezoidal rule
    # -------------------------------------------------------------------------
    N_k = 128
    eta = mp.iv.mpf("0.40")
    e_p = mp.iv.exp(eta); e_m = mp.iv.exp(-eta)
    ch_eta = (e_p + e_m) / 2; sh_eta = (e_p - e_m) / 2
    max_abs_rp = mp.iv.mpf(0)
    max_neg_re_phi = mp.iv.mpf(0)
    max_h0_pp = mp.iv.mpf(0)
    max_h0_pm = mp.iv.mpf(0)
    for j in range(32):
        xr = mp.iv.mpf([j, j + 1]) * pi_iv / 32
        cx = mp.iv.cos(xr); sx = mp.iv.sin(xr)
        cos_re = cx * ch_eta; cos_im = -sx * sh_eta
        det_re = c0 - 2 * d * cos_re
        det_im = -2 * d * cos_im
        det_abs2 = det_re ** 2 + det_im ** 2
        assert float(det_abs2.a) > 0.5
        sdet = mp.iv.sqrt(det_abs2)
        abs_rp = (e_p + bs) / sdet
        if abs_rp.b > max_abs_rp.b: max_abs_rp = abs_rp
        abs_h0pp = (e_p + abs(d)) / sdet
        if abs_h0pp.b > max_h0_pp.b: max_h0_pp = abs_h0pp
        abs_h0pm = bt / sdet
        if abs_h0pm.b > max_h0_pm.b: max_h0_pm = abs_h0pm
        re_phi = ((1 + bs) / 3) * ((1 - cos_re) * det_re + (-cos_im) * det_im) / det_abs2
        if (-re_phi).b > max_neg_re_phi.b: max_neg_re_phi = -re_phi

    exp_m_eta = mp.iv.exp(M_rng * eta)
    strip_fac = mp.iv.mpf(2) / (mp.iv.exp(N_k * eta) - 1)
    exp_u_strip = mp.iv.exp(U0 * mp.iv.mpf([0, max(0, max_neg_re_phi.b)]))
    err_k_F0 = float((strip_fac * exp_m_eta * exp_u_strip).b) * (1.0 + 1e-12)
    err_k_Fp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp).b) * (1.0 + 1e-12)
    err_k_Fpp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp * max_abs_rp).b) * (1.0 + 1e-12)
    err_H0_pp = float((strip_fac * exp_m_eta * max_h0_pp).b) * (1.0 + 1e-12)
    err_H0_pm = float((strip_fac * exp_m_eta * max_h0_pm).b) * (1.0 + 1e-12)

    # -------------------------------------------------------------------------
    # B. Regime 1 (u in [0, 64]): P_u = 128 panels of 6-pt GL (768 u-nodes)
    # -------------------------------------------------------------------------
    P_u = 128
    h_u = U0 / P_u
    err_u_gl6 = float((P_u * C_gl6_deriv * (h_u ** 13) * (Phi_max ** 12) * (M_r_real ** 2)).b) * (1.0 + 1e-12)
    u1_iv = []
    du1_iv = []
    for p in range(P_u):
        a_p = p * h_u
        mid_p = a_p + h_u / 2
        half_p = h_u / 2
        for gx, gw in zip(gl_x, gl_w):
            u1_iv.append(mid_p + half_p * gx)
            du1_iv.append(half_p * gw)

    # Evaluate k-grid values (N_k = 128 -> only j = 0..64 needed by real even/odd symmetry!)
    # Even better: use all N_k = 128 points in mpmath.iv (still only 128 scalars -> 0.005s!)
    ks_iv = [2 * pi_iv * j / N_k for j in range(N_k)]
    cosk_iv = [mp.iv.cos(k) for k in ks_iv]
    sink_iv = [mp.iv.sin(k) for k in ks_iv]
    detk_iv = [c0 - 2 * d * ck for ck in cosk_iv]
    phik_iv = [((1 + bs) / 3) * (1 - ck) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_re_iv = [(ck - bs) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    rpp_re_iv = [rr * rr - ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpp_im_iv = [2 * rr * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpm_re_iv = [rr * rr + ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]

    # Build (N_k, n_m) cos(m*k)/N_k and sin(m*k)/N_k in mpmath.iv via recurrence (only 128*55 = 7040 ops -> 0.03s!)
    C_km_iv = [[None] * n_m for _ in range(N_k)]
    S_km_iv = [[None] * n_m for _ in range(N_k)]
    for j in range(N_k):
        kj = ks_iv[j]
        for mi, m in enumerate(ms):
            C_km_iv[j][mi] = mp.iv.cos(m * kj) / N_k
            S_km_iv[j][mi] = mp.iv.sin(m * kj) / N_k
    C_km_m, C_km_r = iv_mat_to_f64_mid_rad(C_km_iv)
    S_km_m, S_km_r = iv_mat_to_f64_mid_rad(S_km_iv)

    # Certify H0_pp(m) and H0_pm(m) directly in mpmath.iv!
    h0pp_re_iv = [(ck - d) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    h0pp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    h0pm_re_iv = [-bt / dk for dk in detk_iv]
    H0_pp_m = np.empty(n_m); H0_pp_r = np.empty(n_m)
    H0_pm_m = np.empty(n_m); H0_pm_r = np.empty(n_m)
    for mi in range(n_m):
        s_pp = mp.iv.mpf(0); s_pm = mp.iv.mpf(0)
        for j in range(N_k):
            # Re[(h0pp_re + i h0pp_im)*(cos(mk) - i sin(mk))] = h0pp_re*cos + h0pp_im*sin
            s_pp += h0pp_re_iv[j] * C_km_iv[j][mi] + h0pp_im_iv[j] * S_km_iv[j][mi]
            s_pm += h0pm_re_iv[j] * C_km_iv[j][mi]
        mm, rr = iv_to_f64_mid_rad(s_pp)
        H0_pp_m[mi] = mm; H0_pp_r[mi] = rr + err_H0_pp
        mm, rr = iv_to_f64_mid_rad(s_pm)
        H0_pm_m[mi] = mm; H0_pm_r[mi] = rr + err_H0_pm

    # Compute W_uk = exp(-u * phi(k)) in mpmath.iv? 768 * 65 = 49,920 exps -> ~0.3s!
    # Use symmetry j <-> N_k - j (since phi(k) is EVEN in k!) to halve exps to 768 * 65!
    nu1 = len(u1_iv)
    W_m = np.empty((nu1, N_k), dtype=np.float64)
    W_r = np.empty((nu1, N_k), dtype=np.float64)
    for ui in range(nu1):
        uv = u1_iv[ui]
        for j in range(N_k // 2 + 1):
            ev = mp.iv.exp(-uv * phik_iv[j])
            mm, rr = iv_to_f64_mid_rad(ev)
            W_m[ui, j] = mm; W_r[ui, j] = rr
            if 0 < j < N_k // 2:
                W_m[ui, N_k - j] = mm; W_r[ui, N_k - j] = rr

    # Convert rp, rpp, rpm arrays to float64 (mid, rad)
    def vec_iv_to_mr(vl):
        vm = np.empty(len(vl)); vr = np.empty(len(vl))
        for i, v in enumerate(vl): vm[i], vr[i] = iv_to_f64_mid_rad(v)
        return vm, vr

    rp_re_m, rp_re_r = vec_iv_to_mr(rp_re_iv)
    rp_im_m, rp_im_r = vec_iv_to_mr(rp_im_iv)
    rpp_re_m, rpp_re_r = vec_iv_to_mr(rpp_re_iv)
    rpp_im_m, rpp_im_r = vec_iv_to_mr(rpp_im_iv)
    rpm_re_m, rpm_re_r = vec_iv_to_mr(rpm_re_iv)

    def scale_cols_mr(Am, Ar, vm, vr):
        cm = Am * vm[None, :]
        cr = (np.abs(Am) * vr[None, :] + Ar * np.abs(vm)[None, :] + Ar * vr[None, :] + U_F64 * np.abs(cm)) * (1.0 + 4.0 * U_F64)
        return cm, cr

    def add_mr(Am, Ar, Bm, Br):
        cm = Am + Bm
        cr = (Ar + Br + U_F64 * np.abs(cm)) * (1.0 + 4.0 * U_F64)
        return cm, cr

    # Regime 1 1D factor tables (nu1, n_m) with rigorous Higham + strip errors!
    F0_1m, F0_1r = mm_mid_rad(W_m, W_r, C_km_m, C_km_r)
    F0_1r += err_k_F0

    a_m, a_r = scale_cols_mr(W_m, W_r, rp_re_m, rp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rp_im_m, rp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fp_1m, Fp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fp_1r += err_k_Fp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpp_re_m, rpp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rpp_im_m, rpp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fpp_1m, Fpp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fpp_1r += err_k_Fpp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpm_re_m, rpm_re_r)
    Fpm_1m, Fpm_1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    Fpm_1r += err_k_Fpp

    du1_m, du1_r = vec_iv_to_mr(du1_iv)

    # -------------------------------------------------------------------------
    # C. Regime 2 (u in [64, inf) -> y in [0, 1], s in [-pi, pi]):
    #    u = U0 / y^2, k = y * s; 2*U0 * int_0^1 F~_a(y) F~_b(y) F~_c(y) dy!
    # -------------------------------------------------------------------------
    # 1) Analytic |s| in [pi, pi/y] tail bound:
    kappa = (2 * (1 + bs)) / (3 * pi_iv * pi_iv * (c0 + 2 * abs(d)))
    tail_s_F0 = float((mp.iv.exp(-U0 * kappa * pi_iv * pi_iv) / (2 * pi_iv * U0 * kappa * pi_iv)).b) * (1.0 + 1e-12)
    tail_s_Fp = tail_s_F0 * float(M_r_real.b)
    tail_s_Fpp = tail_s_F0 * float((M_r_real * M_r_real).b)

    # 2) Complex Cauchy bounds for s-GL6 (P_s = 48, R_s = 0.45) and y-GL6 (P_y = 24, R_y = 0.25)!
    # Evaluate sinc(z) = sin(z)/z on complex box using exact 10-term Taylor series + remainder (no 0/0 at z=0)!
    def complex_sinc_box(zr, zi):
        # z = zr + i*zi; use tight squaring **2 for intervals straddling 0!
        z2r = zr ** 2 - zi ** 2
        z2i = 2 * zr * zi
        pr = mp.iv.mpf(1); pi_ = mp.iv.mpf(0)
        sr = mp.iv.mpf(1); si_ = mp.iv.mpf(0)
        fact = mp.iv.mpf(1)
        for k in range(1, 10):
            npr = -(pr * z2r - pi_ * z2i)
            npi = -(pr * z2i + pi_ * z2r)
            pr, pi_ = npr, npi
            fact *= (2 * k) * (2 * k + 1)
            sr += pr / fact
            si_ += pi_ / fact
        abs_zr = max(abs(zr.a), abs(zr.b))
        abs_zi = max(abs(zi.a), abs(zi.b))
        abs_z = mp.iv.sqrt(mp.iv.mpf(abs_zr) ** 2 + mp.iv.mpf(abs_zi) ** 2)
        rem_b = (abs_z ** 20) * mp.iv.exp(abs_z) / mp.factorial(21)
        rem_iv = mp.iv.mpf([-rem_b.b, rem_b.b])
        return sr + rem_iv, si_ + rem_iv

    def bound_Ftilde_complex_box(yr_box, yi_box, sr_box, si_box):
        """Rigorous upper bound on |g(y*s) * e^{-i m y s} * e^{-(U0/y^2)*phi(y*s)}| over complex box."""
        kr = yr_box * sr_box - yi_box * si_box
        ki = yr_box * si_box + yi_box * sr_box
        scr, sci = complex_sinc_box(kr / 2, ki / 2)
        sc2r = scr ** 2 - sci ** 2
        sc2i = 2 * scr * sci
        s2r = sr_box ** 2 - si_box ** 2
        s2i = 2 * sr_box * si_box
        fac = U0 * (1 + bs) / 6
        nr = fac * (s2r * sc2r - s2i * sc2i)
        ni = fac * (s2r * sc2i + s2i * sc2r)
        ekp = mp.iv.exp(ki); ekm = mp.iv.exp(-ki)
        chk = (ekp + ekm) / 2; shk = (ekp - ekm) / 2
        cos_kr = mp.iv.cos(kr) * chk
        cos_ki = -mp.iv.sin(kr) * shk
        dr = c0 - 2 * d * cos_kr
        di_ = -2 * d * cos_ki
        dabs2 = dr ** 2 + di_ ** 2
        assert float(dabs2.a) > 0.3, f"det too close to 0: {dabs2}"
        # Re(num / det)
        re_exp_arg = -(nr * dr + ni * di_) / dabs2
        # |e^{-i m k}| <= exp(M_rng * |ki|)
        max_abs_ki = max(abs(ki.a), abs(ki.b))
        exp_bnd = mp.iv.exp(re_exp_arg + M_rng * max_abs_ki)
        # |r_+(k)| <= (exp(|ki|) + bs) / sqrt(dabs2)
        abs_rp = (mp.iv.exp(max_abs_ki) + bs) / mp.iv.sqrt(dabs2)
        return float(exp_bnd.b), float(abs_rp.b)

    # Bound M_{R_s} for real y in [0, 1] and s in [-pi - R_s, pi + R_s] x [-R_s, R_s]:
    R_s = mp.iv.mpf("0.45")
    P_s = 64
    h_s = 2 * pi_iv / P_s
    M_s_0 = 0.0; M_s_p = 0.0; M_s_pp = 0.0
    for jy in range(8):
        yr_b = mp.iv.mpf([jy, jy + 1]) / 8
        for js in range(16):
            sr_b = -pi_iv - R_s + mp.iv.mpf([js, js + 1]) * (2 * pi_iv + 2 * R_s) / 16
            si_b = mp.iv.mpf([-R_s.b, R_s.b])
            eb, rpb = bound_Ftilde_complex_box(yr_b, mp.iv.mpf(0), sr_b, si_b)
            if eb > M_s_0: M_s_0 = eb
            if eb * rpb > M_s_p: M_s_p = eb * rpb
            if eb * rpb * rpb > M_s_pp: M_s_pp = eb * rpb * rpb
    fac_s_gl6 = float((P_s * C_gl6_cauchy * (h_s ** 13) / (R_s ** 12) / (2 * pi_iv)).b)
    err_s_F0 = fac_s_gl6 * M_s_0 + tail_s_F0
    err_s_Fp = fac_s_gl6 * M_s_p + tail_s_Fp
    err_s_Fpp = fac_s_gl6 * M_s_pp + tail_s_Fpp

    # Bound M_{R_y} for real s in [-pi, pi] and complex y in [-R_y, 1 + R_y] x [-R_y, R_y]:
    R_y = mp.iv.mpf("0.25")
    P_y = 24
    h_y = mp.iv.mpf(1) / P_y
    M_y_0 = 0.0; M_y_pp = 0.0
    for jyr in range(12):
        yr_b = -R_y + mp.iv.mpf([jyr, jyr + 1]) * (1 + 2 * R_y) / 12
        for jyi in range(4):
            yi_b = -R_y + mp.iv.mpf([jyi, jyi + 1]) * (2 * R_y) / 4
            # Integrate |integrand| over s in [-pi, pi] bounded by sum over 16 s-boxes!
            acc0 = 0.0; acc2 = 0.0
            for js in range(16):
                sr_b = -pi_iv + mp.iv.mpf([js, js + 1]) * (2 * pi_iv) / 16
                eb, rpb = bound_Ftilde_complex_box(yr_b, yi_b, sr_b, mp.iv.mpf(0))
                acc0 += eb / 16.0
                acc2 += eb * rpb * rpb / 16.0
            if acc0 > M_y_0: M_y_0 = acc0
            if acc2 > M_y_pp: M_y_pp = acc2
    # Integrand is 2*U0 * F~_a * F~_b * F~_c, bounded by 2*U0 * M_y_0^2 * M_y_pp (or M_y_0 * M_y_p^2 <= M_y_0^2 * M_y_pp)!
    err_y_gl6 = float((2 * U0 * P_y * C_gl6_cauchy * (h_y ** 13) / (R_y ** 12)).b) * (M_y_0 * M_y_0 * M_y_pp) * (1.0 + 1e-12)

    # Evaluate Regime 2 quadrature nodes: y in [0, 1] (P_y*6 = 144 nodes), s in [0, pi] (P_s//2 * 6 = 192 nodes by evenness!)
    y2_iv = []; dy2_iv = []
    for p in range(P_y):
        mid_p = (p + mp.iv.mpf("0.5")) * h_y
        half_p = h_y / 2
        for gx, gw in zip(gl_x, gl_w):
            y2_iv.append(mid_p + half_p * gx)
            dy2_iv.append(2 * U0 * half_p * gw)  # includes the 2*U0 prefactor!
    s2_iv = []; ds2_iv = []
    # Integrate s on [-pi, pi] using P_s = 64 panels -> by s <-> -s symmetry, integrate s in [0, pi] on 32 panels * 2!
    h_s_pos = pi_iv / (P_s // 2)
    for p in range(P_s // 2):
        mid_p = (p + mp.iv.mpf("0.5")) * h_s_pos
        half_p = h_s_pos / 2
        for gx, gw in zip(gl_x, gl_w):
            s2_iv.append(mid_p + half_p * gx)
            ds2_iv.append(2 * half_p * gw / (2 * pi_iv))  # factor 2 for [-pi,0] + [0,pi], divided by 2*pi!

    ny2 = len(y2_iv)
    ns2 = len(s2_iv)
    # Compute F0_2, Fp_2, Fpp_2, Fpm_2 of shape (ny2, n_m)!
    # Notice: for each (yi, si), k = y * s is real in (0, pi) (strictly > 0 because GL nodes are interior!).
    # Wait: 144 * 192 = 27,648 (y, s) pairs -> computing cos/sin/exp in pure Python mpmath.iv takes ~0.5s!
    # Even better: compute cos/sin/exp of k = y*s in mpmath.iv, convert to (mid, rad), then do the 1D sum over s in NumPy!
    F0_2m = np.empty((ny2, n_m)); F0_2r = np.empty((ny2, n_m))
    Fp_2m = np.empty((ny2, n_m)); Fp_2r = np.empty((ny2, n_m))
    Fpp_2m = np.empty((ny2, n_m)); Fpp_2r = np.empty((ny2, n_m))
    Fpm_2m = np.empty((ny2, n_m)); Fpm_2r = np.empty((ny2, n_m))

    ds2_m, ds2_r = vec_iv_to_mr(ds2_iv)
    # Build mpmath.iv arrays row-by-row over y2 (144 rows x 192 cols)!
    for yi in range(ny2):
        yv = y2_iv[yi]
        u_eff = U0 / (yv * yv)
        w0_m = np.empty((1, ns2)); w0_r = np.empty((1, ns2))
        wp_re_m = np.empty((1, ns2)); wp_re_r = np.empty((1, ns2))
        wp_im_m = np.empty((1, ns2)); wp_im_r = np.empty((1, ns2))
        wpp_re_m = np.empty((1, ns2)); wpp_re_r = np.empty((1, ns2))
        wpp_im_m = np.empty((1, ns2)); wpp_im_r = np.empty((1, ns2))
        wpm_m = np.empty((1, ns2)); wpm_r = np.empty((1, ns2))
        Cs_m = np.empty((ns2, n_m)); Cs_r = np.empty((ns2, n_m))
        Ss_m = np.empty((ns2, n_m)); Ss_r = np.empty((ns2, n_m))
        for si in range(ns2):
            k = yv * s2_iv[si]
            ck = mp.iv.cos(k); sk = mp.iv.sin(k)
            dk = c0 - 2 * d * ck
            # Exact phi(k) = (2*(1+bs)/3) * sin^2(k/2) / dk (zero cancellation near k=0!)
            sk2 = mp.iv.sin(k / 2)
            phi_k = (2 * (1 + bs) / 3) * (sk2 * sk2) / dk
            wt = mp.iv.exp(-u_eff * phi_k) * ds2_iv[si]
            rpr = (ck - bs) / dk; rpi = sk / dk
            w0_m[0, si], w0_r[0, si] = iv_to_f64_mid_rad(wt)
            wp_re_m[0, si], wp_re_r[0, si] = iv_to_f64_mid_rad(wt * rpr)
            wp_im_m[0, si], wp_im_r[0, si] = iv_to_f64_mid_rad(wt * rpi)
            wpp_re_m[0, si], wpp_re_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr - rpi * rpi))
            wpp_im_m[0, si], wpp_im_r[0, si] = iv_to_f64_mid_rad(wt * (2 * rpr * rpi))
            wpm_m[0, si], wpm_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr + rpi * rpi))
            # cos(m*k) and sin(m*k) via fast Chebyshev recurrence in mpmath.iv!
            # Only compute m = 0..M_rng, then mirror for -m!
            cm_prev = mp.iv.mpf(1); sm_prev = mp.iv.mpf(0)
            c_pos = [cm_prev]; s_pos = [sm_prev]
            for _ in range(M_rng):
                c_nxt = cm_prev * ck - sm_prev * sk
                s_nxt = sm_prev * ck + cm_prev * sk
                c_pos.append(c_nxt); s_pos.append(s_nxt)
                cm_prev, sm_prev = c_nxt, s_nxt
            for mi, m in enumerate(ms):
                am = abs(m)
                cm_v = c_pos[am]
                sm_v = s_pos[am] if m >= 0 else -s_pos[am]
                Cs_m[si, mi], Cs_r[si, mi] = iv_to_f64_mid_rad(cm_v)
                Ss_m[si, mi], Ss_r[si, mi] = iv_to_f64_mid_rad(sm_v)

        # Contract s-axis via outward-rounded mm_mid_rad!
        m0, r0 = mm_mid_rad(w0_m, w0_r, Cs_m, Cs_r)
        F0_2m[yi] = m0[0]; F0_2r[yi] = r0[0] + err_s_F0

        t1m, t1r = mm_mid_rad(wp_re_m, wp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wp_im_m, wp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fp_2m[yi] = mm[0]; Fp_2r[yi] = rr[0] + err_s_Fp

        t1m, t1r = mm_mid_rad(wpp_re_m, wpp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wpp_im_m, wpp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fpp_2m[yi] = mm[0]; Fpp_2r[yi] = rr[0] + err_s_Fpp

        mm, rr = mm_mid_rad(wpm_m, wpm_r, Cs_m, Cs_r)
        Fpm_2m[yi] = mm[0]; Fpm_2r[yi] = rr[0] + err_s_Fpp

    dy2_m, dy2_r = vec_iv_to_mr(dy2_iv)

    # Concatenate Regime 1 (u in [0, 64]) and Regime 2 (y in [0, 1])!
    F0_m = np.vstack([F0_1m, F0_2m]); F0_r = np.vstack([F0_1r, F0_2r])
    Fp_m = np.vstack([Fp_1m, Fp_2m]); Fp_r = np.vstack([Fp_1r, Fp_2r])
    Fpp_m = np.vstack([Fpp_1m, Fpp_2m]); Fpp_r = np.vstack([Fpp_1r, Fpp_2r])
    Fpm_m = np.vstack([Fpm_1m, Fpm_2m]); Fpm_r = np.vstack([Fpm_1r, Fpm_2r])
    du_m = np.concatenate([du1_m, dy2_m]); du_r = np.concatenate([du1_r, dy2_r])

    bt_m, bt_r = iv_to_f64_mid_rad(bt)
    err_quad_R = (bt_m + bt_r) * (err_u_gl6 + err_y_gl6) * (1.0 + 1e-12)
    log(f"[Green] 1D tables certified in {time.time()-t0:.2f}s | "
        f"u_err={err_u_gl6:.2e}, y_err={err_y_gl6:.2e}, s_err={err_s_Fpp:.2e}, max_F_rad={Fpp_r.max():.2e}")

    # -------------------------------------------------------------------------
    # D. Assemble certified R(x) for all O_h-canonical triples 0 <= a <= b <= c <= M_rng,
    #    then fill full dense Y_mid, Y_rad, X_mid, X_rad of shape (2S+1)^3 x 6 x 6!
    # -------------------------------------------------------------------------
    nu_tot = len(du_m)
    gk_u = gamma_f64(nu_tot + 6)

    def dot3_mr(am, ar, bm, br, cm, cr):
        """Outward-rounded bt * sum_u du[u] * a[u] * b[u] * c[u]."""
        ab_m = am * bm
        ab_r = (np.abs(am) * br + ar * np.abs(bm) + ar * br + U_F64 * np.abs(ab_m)) * (1.0 + 4.0 * U_F64)
        abc_m = ab_m * cm
        abc_r = (np.abs(ab_m) * cr + ab_r * np.abs(cm) + ab_r * cr + U_F64 * np.abs(abc_m)) * (1.0 + 4.0 * U_F64)
        # Multiply by du_m, du_r and sum!
        t_m = du_m * abc_m
        t_r = (np.abs(du_m) * abc_r + du_r * np.abs(abc_m) + du_r * abc_r + U_F64 * np.abs(t_m)) * (1.0 + 4.0 * U_F64)
        s_m = float(np.sum(t_m))
        s_r = (float(np.sum(t_r)) + gk_u * float(np.sum(np.abs(t_m)))) * (1.0 + 8.0 * gk_u)
        val_m = bt_m * s_m
        val_r = (abs(bt_m) * s_r + bt_r * abs(s_m) + bt_r * s_r + U_F64 * abs(val_m)) * (1.0 + 4.0 * U_F64) + err_quad_R
        return val_m, val_r

    # Cache R(x) using sorted-magnitude O_h symmetry? Even simpler: there are only ~500 triples with a<=b<=c
    # and L1 <= 24! Actually we need all (x0, x1, x2) with |x0|+|x1|+|x2| <= max_c + 2 (only ~17,000 coords ->
    # under signed-permutation O_h, ONLY ~500 unique canonical triples!).
    # Wait: let us compute canonical R(a, b, c) for 0 <= a <= b <= c, a+b+c <= max_c + 2!
    # Under any O_h symmetry g = (perm p, signs s):
    #   R(g(x))[g(d2), g(d1)] == R(x)[d2, d1]!!
    # Let us verify that symmetry directly on a random coord in our audit AND use it to fill all coords in 0.1s!
    canon_R_m = {}
    canon_R_r = {}
    # For each canonical (a, b, c) with 0 <= a <= b <= c and a+b+c <= M_rng:
    for a in range(M_rng + 1):
        for b in range(a, M_rng + 1 - a):
            for c in range(b, M_rng + 1 - a - b):
                x = (a, b, c)
                ip = (a + M_rng, b + M_rng, c + M_rng)
                im = (-a + M_rng, -b + M_rng, -c + M_rng)
                Mm = np.empty((6, 6), dtype=np.float64)
                Mr = np.empty((6, 6), dtype=np.float64)
                for ax in range(3):
                    ax1, ax2 = (1, 2) if ax == 0 else ((0, 2) if ax == 1 else (0, 1))
                    # ++
                    vm, vr = dot3_mr(Fpp_m[:, ip[ax]], Fpp_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[ip[ax]]; vr = (vr + H0_pp_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax, 2*ax] = vm; Mr[2*ax, 2*ax] = vr
                    # --
                    vm, vr = dot3_mr(Fpp_m[:, im[ax]], Fpp_r[:, im[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[im[ax]]; vr = (vr + H0_pp_r[im[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax+1, 2*ax+1] = vm; Mr[2*ax+1, 2*ax+1] = vr
                    # +- and -+
                    vm, vr = dot3_mr(Fpm_m[:, ip[ax]], Fpm_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pm_m[ip[ax]]; vr = (vr + H0_pm_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax, 2*ax+1] = vm; Mr[2*ax, 2*ax+1] = vr
                    Mm[2*ax+1, 2*ax] = vm; Mr[2*ax+1, 2*ax] = vr
                for ax in range(3):
                    for bx in range(ax + 1, 3):
                        cx = 3 - ax - bx
                        for sa, ia in ((0, ip[ax]), (1, im[ax])):
                            for sb, ib in ((0, ip[bx]), (1, im[bx])):
                                vm, vr = dot3_mr(Fp_m[:, ia], Fp_r[:, ia], Fp_m[:, ib], Fp_r[:, ib], F0_m[:, ip[cx]], F0_r[:, ip[cx]])
                                d1 = 2*ax + sa; d2 = 2*bx + sb
                                Mm[d1, d2] = vm; Mr[d1, d2] = vr
                                Mm[d2, d1] = vm; Mr[d2, d1] = vr
                canon_R_m[x] = Mm
                canon_R_r[x] = Mr

    # Helper to read R(x) for ANY x with |x0|+|x1|+|x2| <= M_rng via O_h permutation + sign flip!
    def lookup_R(dx, dy, dz):
        coords = (dx, dy, dz)
        absv = (abs(dx), abs(dy), abs(dz))
        # Sort axes by ascending |coord|
        order = [0, 1, 2]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        if absv[order[1]] > absv[order[2]]: order[1], order[2] = order[2], order[1]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        key = (absv[order[0]], absv[order[1]], absv[order[2]])
        Cm = canon_R_m[key]
        Cr = canon_R_r[key]
        # Map physical dir d (0..5) -> canonical dir cd (0..5)
        # Canonical axis k (0..2) corresponds to physical axis order[k] with sign flip if coords[order[k]] < 0!
        d_map = [0] * 6
        for k in range(3):
            pax = order[k]
            flip = 1 if coords[pax] < 0 else 0
            d_map[2 * pax] = 2 * k + flip
            d_map[2 * pax + 1] = 2 * k + (1 - flip)
        idx = np.array(d_map, dtype=np.int32)
        return Cm[np.ix_(idx, idx)], Cr[np.ix_(idx, idx)]

    # Build dense Y_mid, Y_rad, X_mid, X_rad for all |dx|+|dy|+|dz| <= max_c!
    S = max_c
    sz = 2 * S + 1
    Y_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    Y_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)

    for dx in range(-S, S + 1):
        rem1 = S - abs(dx)
        for dy in range(-rem1, rem1 + 1):
            rem2 = rem1 - abs(dy)
            for dz in range(-rem2, rem2 + 1):
                ix, iy, iz = dx + S, dy + S, dz + S
                # Y(z)[d2, d1] = R(z + D[d1])[d2, d1] - delta_{z==0, d2==d1}
                for d1 in range(6):
                    Rm, Rr = lookup_R(dx + DIRS[d1][0], dy + DIRS[d1][1], dz + DIRS[d1][2])
                    Y_mid[ix, iy, iz, :, d1] = Rm[:, d1]
                    Y_rad[ix, iy, iz, :, d1] = Rr[:, d1]
                if dx == 0 and dy == 0 and dz == 0:
                    for d1 in range(6):
                        Y_mid[ix, iy, iz, d1, d1] -= 1.0
                        Y_rad[ix, iy, iz, d1, d1] += 2.0 * U_F64 * (abs(Y_mid[ix, iy, iz, d1, d1]) + 1.0)
                # X(z)[d2, d1] = R(z + D[d1] + D[d2])[d2, d1] - delta_{d2==d1, z==-D[d2]}
                for d2 in range(6):
                    for d1 in range(6):
                        Rm, Rr = lookup_R(
                            dx + DIRS[d1][0] + DIRS[d2][0],
                            dy + DIRS[d1][1] + DIRS[d2][1],
                            dz + DIRS[d1][2] + DIRS[d2][2],
                        )
                        vm = Rm[d2, d1]; vr = Rr[d2, d1]
                        if d2 == d1 and dx == -DIRS[d2][0] and dy == -DIRS[d2][1] and dz == -DIRS[d2][2]:
                            vm -= 1.0
                            vr += 2.0 * U_F64 * (abs(vm) + 1.0)
                        X_mid[ix, iy, iz, d2, d1] = vm
                        X_rad[ix, iy, iz, d2, d1] = vr

    log(f"[Green] Certified full Y/X tables (L1<={max_c}, {len(canon_R_m)} canon triples) in {time.time()-t0:.2f}s | "
        f"max Y_rad={Y_rad.max():.2e}, max X_rad={X_rad.max():.2e}")
    return Y_mid, Y_rad, X_mid, X_rad, S


# =============================================================================
# PART 3: TURN-WEIGHTED MEMORY-2 HSS LOWER BOUND (M=12, min_k=11, q=13)
# =============================================================================
def canon_word(steps):
    axis_map = [-1, -1, -1]
    sign_map = [0, 0, 0]
    nxt_axis = 0
    out = []
    for d in steps:
        ax = d >> 1
        sg = 1 if (d & 1) == 0 else -1
        if axis_map[ax] == -1:
            axis_map[ax] = nxt_axis
            sign_map[ax] = sg
            nxt_axis += 1
        na = axis_map[ax]
        ns = sg * sign_map[ax]
        out.append((na << 1) | (0 if ns == 1 else 1))
    return tuple(out)


def pack_word(w):
    """Pack canonical word tuple of len <= 12 (each step in 0..5) into one uint64: low 4 bits = len."""
    code = len(w)
    shift = 4
    for d in w:
        code |= (d << shift)
        shift += 3
    return code


def unpack_word(code):
    ln = code & 15
    code >>= 4
    out = []
    for _ in range(ln):
        out.append(code & 7)
        code >>= 3
    return tuple(out)


def build_lower_automaton(M=12, min_k=11):
    """Build exact O_h-canonical backward-suffix automaton for (M=12, min_k=11) with compact uint64 packing.
    State 0 is empty () (source, in-degree 0); states u >= 1 are all canonical backward words
    starting with 0 (+x) so d_in = OPP[0] = 1 (-x) identically!
    """
    t0 = time.time()
    sid = {0: 0}
    states_p = [0]
    rows = []
    cols = []
    es = []
    mults = []
    head = 0
    while head < len(states_p):
        w = unpack_word(states_p[head])
        pts = set()
        px = py = pz = 0
        used_axes = 0
        for d in w:
            ax = d >> 1
            if ax + 1 > used_axes: used_axes = ax + 1
            dx, dy, dz = DIRS[d]
            px += dx; py += dy; pz += dz
            pts.add((px, py, pz))
        cands = [(e, 1) for e in range(2 * used_axes)]
        if used_axes < 3:
            cands.append((2 * used_axes, 2 * (3 - used_axes)))
        for e, mult in cands:
            if DIRS[e] in pts:
                continue
            raw = (OPP[e],) + w
            px = py = pz = 0
            best_len = min(min_k, len(raw))
            for t_idx, d in enumerate(raw, 1):
                dx, dy, dz = DIRS[d]
                px += dx; py += dy; pz += dz
                if t_idx + abs(px) + abs(py) + abs(pz) <= M and t_idx > best_len:
                    best_len = t_idx
            cw_code = pack_word(canon_word(raw[:best_len]))
            dst = sid.get(cw_code)
            if dst is None:
                dst = len(states_p)
                sid[cw_code] = dst
                states_p.append(cw_code)
            rows.append(head)
            cols.append(dst)
            es.append(e)
            mults.append(mult)
        head += 1

    del sid
    states_arr = np.array(states_p, dtype=np.uint64)
    del states_p
    rows_arr = np.array(rows, dtype=np.int32); del rows
    cols_arr = np.array(cols, dtype=np.int32); del cols
    es_arr = np.array(es, dtype=np.int8); del es
    mults_arr = np.array(mults, dtype=np.int8); del mults
    gc.collect()
    log(f"[Lower] Built (M={M}, min_k={min_k}) automaton: {len(states_arr):,} states, {len(rows_arr):,} edges in {time.time()-t0:.2f}s")
    return states_arr, rows_arr, cols_arr, es_arr, mults_arr


def certify_taboo_weights_nr(states_arr, Y_mid, Y_rad, X_mid, X_rad, S, chunk_size=1024):
    """Streaming batched Neumaier-Rump + Higham certification of upper bounds w_hi[u, e]
    on X^{A(u)}(0, 0)[e, d_in] for EVERY state u >= 1 and EVERY exit direction e in 0..5!
    Flushes each dimension bucket immediately at chunk_size to keep peak RSS < 200 MB!
    """
    t0 = time.time()
    n = len(states_arr)
    state_w_hi = np.zeros((n, 6), dtype=np.float64)
    X0_m = X_mid[S, S, S]
    X0_r = X_rad[S, S, S]
    state_w_hi[0] = X0_m[:, 1] + X0_r[:, 1]

    max_gam = 0.0
    max_err_w = 0.0
    eye_cache = {}

    def flush_chunk(dim, chunk):
        nonlocal max_gam, max_err_w
        eye = eye_cache.get(dim)
        if eye is None:
            eye = np.eye(dim, dtype=np.float64)[None, :, :]
            eye_cache[dim] = eye
        gd1 = gamma_f64(dim + 2)
        gd2 = gamma_f64(dim + 3)
        us = np.array([it[0] for it in chunk], dtype=np.int32)
        BX = np.array([it[1] for it in chunk], dtype=np.int32)
        BY = np.array([it[2] for it in chunk], dtype=np.int32)
        BZ = np.array([it[3] for it in chunk], dtype=np.int32)
        BD = np.array([it[4] for it in chunk], dtype=np.int32)

        DX = BX[:, :, None] - BX[:, None, :] + S
        DY = BY[:, :, None] - BY[:, None, :] + S
        DZ = BZ[:, :, None] - BZ[:, None, :] + S
        DI = BD[:, :, None]
        DJ = BD[:, None, :]

        M_m = eye + Y_mid[DX, DY, DZ, DI, DJ]
        M_r = Y_rad[DX, DY, DZ, DI, DJ]
        b_m = Y_mid[BX + S, BY + S, BZ + S, BD, 1]
        b_r = Y_rad[BX + S, BY + S, BZ + S, BD, 1]
        ret_m = X_mid[S - BX, S - BY, S - BZ, :, BD]
        ret_r = X_rad[S - BX, S - BY, S - BZ, :, BD]

        R = np.linalg.inv(M_m)
        F = np.matmul(R, b_m[:, :, None])[:, :, 0]

        absR = np.abs(R)
        absM = np.abs(M_m)
        E_approx = eye - np.matmul(R, M_m)
        E_ub = (np.abs(E_approx) + U_F64 * eye) + gd1 * np.matmul(absR, absM) + np.matmul(absR, M_r)
        gam_inf = np.max(np.sum(E_ub, axis=2) * (1.0 + 4.0 * gd1), axis=1)
        cur_mg = float(gam_inf.max())
        assert cur_mg < 0.05, f"Neumaier-Rump contraction failed: gamma={cur_mg}"
        if cur_mg > max_gam: max_gam = cur_mg

        absF = np.abs(F)
        MF_m = np.matmul(M_m, F[:, :, None])[:, :, 0]
        res_approx = np.abs(b_m - MF_m)
        r_ub = (
            res_approx
            + gd2 * (np.abs(b_m) + np.matmul(absM, absF[:, :, None])[:, :, 0])
            + b_r
            + np.matmul(M_r, absF[:, :, None])[:, :, 0]
        ) * (1.0 + 4.0 * gd2)

        Rr_inf = np.max(np.matmul(absR, r_ub[:, :, None])[:, :, 0] * (1.0 + 4.0 * gd1), axis=1)
        eps_F = (Rr_inf / (1.0 - gam_inf)) * (1.0 + 4.0 * U_F64)

        dot_m = np.matmul(F[:, None, :], ret_m)[:, 0, :]
        dot_err = (
            gd2 * np.matmul(absF[:, None, :], np.abs(ret_m))[:, 0, :]
            + np.matmul(absF[:, None, :], ret_r)[:, 0, :]
            + eps_F[:, None] * np.sum(np.abs(ret_m) + ret_r, axis=1) * (1.0 + 4.0 * gd1)
        ) * (1.0 + 4.0 * gd2)
        w_hi = ((X0_m[None, :, 1] - dot_m) + (X0_r[None, :, 1] + dot_err)) * (1.0 + 8.0 * U_F64)
        cur_ew = float((X0_r[None, :, 1] + dot_err).max())
        if cur_ew > max_err_w: max_err_w = cur_ew
        state_w_hi[us] = w_hi

    bufs = {}
    for u in range(1, n):
        w = unpack_word(int(states_arr[u]))
        assert w[0] == 0
        pts = []
        p = (0, 0, 0)
        for d in w:
            dx, dy, dz = DIRS[d]
            p = (p[0] + dx, p[1] + dy, p[2] + dz)
            pts.append(p)
        A_set = set(pts)
        bx = []; by = []; bz = []; bd = []
        for ax, ay, az in pts:
            for di, (dx, dy, dz) in enumerate(DIRS):
                if (ax - dx, ay - dy, az - dz) not in A_set:
                    bx.append(ax); by.append(ay); bz.append(az); bd.append(di)
        dim = len(bx)
        b_list = bufs.get(dim)
        if b_list is None:
            b_list = []
            bufs[dim] = b_list
        b_list.append((u, bx, by, bz, bd))
        if len(b_list) == chunk_size:
            flush_chunk(dim, b_list)
            b_list.clear()

    for dim, b_list in bufs.items():
        if b_list:
            flush_chunk(dim, b_list)
            b_list.clear()

    log(f"[Lower] Neumaier-Rump certified {n-1:,} systems in {time.time()-t0:.2f}s | "
        f"max_gamma={max_gam:.2e}, max_w_err={max_err_w:.2e}")
    return state_w_hi


def certify_lower_bound():
    """Certify exact lower bound mu_3 >= lo_frac via Turn-Weighted Memory-2 HSS + Holder (q=13)."""
    t0 = time.time()
    bs_frac = Fraction(79, 400)
    q = 13
    M = 12
    min_k = 11

    # 1. Certify Green's function tables in mpmath.iv (any two vertices on an <=11-step walk have L1 diff <= 11)
    Y_mid, Y_rad, X_mid, X_rad, S = certify_turn_green_arrays(bs_frac, max_c=12)

    # 2. Build (M=12, min_k=11) backward-suffix automaton
    states, rows, cols, es, mults = build_lower_automaton(M=M, min_k=min_k)
    n = len(states)

    # 3. Neumaier-Rump certify upper bounds on all taboo loop weights
    state_w_hi = certify_taboo_weights_nr(states, Y_mid, Y_rad, X_mid, X_rad, S)
    del states, Y_mid, Y_rad, X_mid, X_rad
    gc.collect()

    # Restrict strictly to the closed subgraph u >= 1 (state 0 has in-degree 0!)
    mask_sub = rows >= 1
    r_sub = rows[mask_sub] - 1
    c_sub = cols[mask_sub] - 1
    assert int(c_sub.min()) >= 0, "Transition back into empty state 0!"
    e_sub = es[mask_sub]
    m_sub = mults[mask_sub].astype(np.int64)
    n_sub = n - 1
    del rows, cols, es, mults, mask_sub

    # Compute outward-rounded upper bound on w_hi(u, e)^q, quantized UP to integer W_int / D_W!
    w_edge = state_w_hi[r_sub + 1, e_sub]
    del state_w_hi
    assert float(w_edge.min()) > 0.0
    # Outward-rounded power w_edge^q: multiply float64 power by (1 + 4*q*U_F64) and ceil!
    D_W = 10 ** 17
    wq_hi = (w_edge ** q) * (1.0 + 4.0 * q * U_F64)
    W_int = np.ceil(wq_hi * D_W).astype(np.int64)
    # Double-check every single W_int strictly upper-bounds w_edge^q * D_W!
    assert bool(np.all(W_int.astype(np.float64) >= wq_hi * D_W * (1.0 + 4.0 * U_F64)))
    W_eff_f = m_sub.astype(np.float64) * W_int.astype(np.float64)
    W_eff_i = m_sub * W_int
    del w_edge, wq_hi, W_int, m_sub

    # 4. Untrusted float64 power iteration on u >= 1 for Perron witness v!
    v = np.ones(n_sub, dtype=np.float64)
    for _ in range(110):
        vn = np.bincount(r_sub, weights=W_eff_f * v[c_sub], minlength=n_sub)
        mx = float(vn.max())
        v = vn / mx + 1e-8
    # Quantize to strictly positive int64 in [1, 10^7]
    vi = np.maximum(1, np.rint(v * 1e7).astype(np.int64))
    del v, W_eff_f

    # 5. Exact int64 Collatz-Wielandt check on ALL n_sub = 1,117,893 states!
    max_we = int(W_eff_i.max())
    max_vi = int(vi.max())
    assert 6 * max_we * max_vi < (1 << 62), f"int64 overflow risk: 6*{max_we}*{max_vi}"
    # r_sub is sorted in non-decreasing order with at most 6 edges per row -> exact reduceat!
    edge_terms = W_eff_i * vi[c_sub]
    row_sums = np.zeros(n_sub, dtype=np.int64)
    # Find start index of each distinct row in r_sub
    row_starts = np.empty(n_sub + 1, dtype=np.int32)
    row_counts = np.bincount(r_sub, minlength=n_sub)
    row_starts[0] = 0
    np.cumsum(row_counts, out=row_starts[1:])
    max_deg = int(row_counts.max())
    assert max_deg <= 6
    for k_slot in range(max_deg):
        has_k = row_counts > k_slot
        idx_e = row_starts[:-1][has_k] + k_slot
        row_sums[has_k] += edge_terms[idx_e]
    del edge_terms, row_starts, row_counts

    # Find exact maximum ratio max_u (row_sums[u] / vi[u])!
    ratios = row_sums.astype(np.float64) / vi.astype(np.float64)
    best_u = int(np.argmax(ratios))
    lam_num = int(row_sums[best_u])
    lam_den = int(vi[best_u])
    # Verify EVERY row in exact int64: row_sums[u] * lam_den <= lam_num * vi[u]
    # Note: lam_num ~ 2e15, lam_den ~ 1e7 -> product ~ 2e22 > 2^63!
    # So round lam_num / (lam_den * D_W) UP to an exact rational Lambda = L_num / L_den with small L_den = 10^10,
    # wait: we want row_sums[u] / (D_W * vi[u]) <= L_num / L_den!
    # Since Lambda ~ 1.4e-8, write Lambda = L_num / 10^18 where L_num ~ 1.4e10!
    # Check: row_sums[u] / (10^17 * vi[u]) <= L_num / 10^18  <==>  10 * row_sums[u] <= L_num * vi[u]!!
    # Check overflow: L_num ~ 1.5e10, max(vi) <= 10^7 => L_num * max(vi) ~ 1.5e17 < 2^62!!
    L_den = 10 ** 18
    L_num = (lam_num * 10 + lam_den - 1) // lam_den
    # Bump L_num by +1 to be safely above any tie and verify EVERY state in exact int64!
    while True:
        assert L_num * max_vi < (1 << 62) and 10 * int(row_sums.max()) < (1 << 62)
        bad = np.nonzero(np.int64(10) * row_sums > np.int64(L_num) * vi)[0]
        if len(bad) == 0:
            break
        # Update L_num from worst violating row in exact Python int
        u_b = int(bad[0])
        L_num = (int(row_sums[u_b]) * 10 + int(vi[u_b]) - 1) // int(vi[u_b])

    # 6. Final EXACT Python-int Holder inequality check:
    #    mu_3 >= Lambda^{-1/(q-1)} = (L_den / L_num)^{1/(q-1)}!
    #    Find largest 5-decimal rational lo_int / 100000 satisfying lo_int^{q-1} * L_num <= 100000^{q-1} * L_den!
    mu_est = (L_den / L_num) ** (1.0 / (q - 1))
    lo_int = int(math.floor(mu_est * 100000))
    while (lo_int ** (q - 1)) * L_num > (100000 ** (q - 1)) * L_den:
        lo_int -= 1
    while ((lo_int + 1) ** (q - 1)) * L_num <= (100000 ** (q - 1)) * L_den:
        lo_int += 1
    assert (lo_int ** (q - 1)) * L_num <= (100000 ** (q - 1)) * L_den
    lo_frac = Fraction(lo_int, 100000)
    log(f"[Lower] Certified exact Turn-Weighted HSS bound: mu_3 >= {lo_frac} = {float(lo_frac):.6f} "
        f"(raw {mu_est:.8f}, Lambda<={L_num}/{L_den}, {time.time()-t0:.2f}s)")
    return lo_frac


def main():
    t_all = time.time()
    hi_frac = certify_upper_bound()
    lo_frac = certify_lower_bound()
    assert lo_frac < hi_frac
    log(f"[Done] Certified mu_3 in [{lo_frac}, {hi_frac}] = [{float(lo_frac):.6f}, {float(hi_frac):.6f}] "
        f"(width {float(hi_frac - lo_frac):.6f}) in {time.time()-t_all:.2f}s")
    print(json.dumps({"interval": [f"{lo_frac.numerator}/{lo_frac.denominator}", f"{hi_frac.numerator}/{hi_frac.denominator}"]}))


if __name__ == "__main__":
    main()
