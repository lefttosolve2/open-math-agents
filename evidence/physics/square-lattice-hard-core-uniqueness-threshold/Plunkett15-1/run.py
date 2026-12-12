"""Unified two-sided certified enclosure for the hard-core uniqueness threshold lambda_u(Z^2).

Certifies lambda_u(Z^2) in [2.791, 5.234] = [2791/1000, 2617/500]:
  1. Lower bound (lambda_u >= 2791/1000 = 2.791):
     Uniform l_1 contraction (rho <= 1 - 2^{-16} = 65535/65536 < 1) for every
     lambda' in (0, 2791/1000] on the relative-(Straight, Right, Left) Godsil-Weitz
     telescoping self-avoiding-walk tree T_SAW, certified on lossless equitable
     quotients at depths M = 14 (9,462 classes) and M = 16 (40,602 classes) using
     24-round outward-rounded 50-digit mpmath.iv per-state reachable log-ratio
     boxes [L_R(sigma), U_R(sigma)] on the boundary-reaching active tree A and
     exact integer concave piecewise-linear Bellman-Perron potentials.
  2. Upper bound (lambda_u <= 2617/500 = 5.234):
     Exact finite-memory Peierls contour growth and rational geometric tail bound
     in the framework of Blanca, Chen, Galvin, Randall, and Tetali (CPC 2019,
     arXiv:1611.01115) at history window W = 34 (11,099,676 states), combining
     the Hole-Filled No-Saddle Rule on (tilde{R}, C) (excluding 1x1 squares with
     four label-0 corners) and 4-connectedness of tilde{R} and C (excluding
     sealed finite K8-components of label-1 centers), with unweighted (s = 1)
     exact int64 row verification A v <= (15801/10000) v and exact Fraction
     Peierls series bound < 1/3.

Floating-point operations are used strictly to propose candidate integer arrays;
every proof inequality is verified in overflow-guarded int64, arbitrary-precision
Python int / Fraction, and outward-rounded 50-digit mpmath.iv interval arithmetic.
"""

from array import array
from fractions import Fraction
import gc
import json
import math
import os
import sys
import time

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import mpmath as mp
import numpy as np

mp.mp.dps = 50
iv = mp.iv
iv.dps = 50

OFF = 32
STRIDE = 64
DX = np.array([1, 0, -1, 0], dtype=np.int16)
DY = np.array([0, 1, 0, -1], dtype=np.int16)
DCELL = DX * STRIDE + DY
# Relative move encoding: 0 = Straight (S), 1 = Right (R), 2 = Left (L).
DD = np.array([0, 3, 1], dtype=np.int8)

B_C = 1 << 19
B2 = B_C * B_C
# Strict uniform contraction factor rho <= 1 - 2^{-16} = 65535/65536 < 1.
B2_STRICT = B2 - (B2 >> 16)
U_SCALE = 1 << 19
NEG_INF = -(1 << 55)
NEG_SLOPE = -(1 << 58)


def check(cond, msg):
    """Runtime verification check independent of Python -O optimization flags."""
    if not cond:
        raise RuntimeError(msg)


def iv_ceil_int(x_iv):
    """Certified integer upper bound: returns int val with val >= x_iv.b."""
    val = int(mp.ceil(mp.mpf(x_iv.b.b)))
    while iv.mpf(val) < x_iv.b:
        val += 1
    check(bool(iv.mpf(val) >= x_iv.b), "iv_ceil_int certification failed")
    return val


def iv_floor_int(x_iv):
    """Certified integer lower bound: returns int val with val <= x_iv.a."""
    val = int(mp.floor(mp.mpf(x_iv.a.a)))
    while iv.mpf(val) > x_iv.a:
        val -= 1
    check(bool(iv.mpf(val) <= x_iv.a), "iv_floor_int certification failed")
    return val


# ============================================================================
# Part 1: Lower Bound (lambda_u >= 2791/1000 = 2.791)
# ============================================================================


def expand_srl_parity(codes, xs, ys, ds, f_even, nf_e, f_odd, nf_o, step_idx):
    """Expand one step of the Weitz SAW tree using bipartite parity-split forbidden sets."""
    p_nxt = 1 - (step_idx & 1)
    f_chk = f_odd[:, :nf_o] if p_nxt == 1 else f_even[:, :nf_e]

    dS = ds
    dR = (ds + 3) & 3
    cur = (xs + OFF).astype(np.int16) * STRIDE + (ys + OFF).astype(np.int16)
    cS = cur + DCELL[dS]
    cR = cur + DCELL[dR]

    out_c, out_x, out_y, out_d, out_fe, out_fo = [], [], [], [], [], []
    for mv in (0, 1, 2):
        nd = (ds + DD[mv]) & 3
        nx = xs + DX[nd]
        ny = ys + DY[nd]
        nc = cur + DCELL[nd]
        ok = ~np.any(f_chk == nc[:, None], axis=1)
        if not np.any(ok):
            continue
        k = int(np.sum(ok))
        out_c.append((codes[ok] << np.uint64(2)) | np.uint64(mv))
        out_x.append(nx[ok])
        out_y.append(ny[ok])
        out_d.append(nd[ok])
        add_n = 1 + mv
        if p_nxt == 1:
            fn = np.empty((k, nf_o + add_n), dtype=np.int16)
            fn[:, :nf_o] = f_odd[ok, :nf_o]
            fn[:, nf_o] = nc[ok]
            if mv >= 1:
                fn[:, nf_o + 1] = cS[ok]
            if mv == 2:
                fn[:, nf_o + 2] = cR[ok]
            out_fo.append((fn, nf_o + add_n))
            out_fe.append((f_even[ok, :nf_e], nf_e))
        else:
            fn = np.empty((k, nf_e + add_n), dtype=np.int16)
            fn[:, :nf_e] = f_even[ok, :nf_e]
            fn[:, nf_e] = nc[ok]
            if mv >= 1:
                fn[:, nf_e + 1] = cS[ok]
            if mv == 2:
                fn[:, nf_e + 2] = cR[ok]
            out_fe.append((fn, nf_e + add_n))
            out_fo.append((f_odd[ok, :nf_o], nf_o))

    if not out_c:
        return (
            np.empty(0, dtype=np.uint64),
            np.empty(0, dtype=np.int16),
            np.empty(0, dtype=np.int16),
            np.empty(0, dtype=np.int8),
            np.empty((0, nf_e), dtype=np.int16),
            nf_e,
            np.empty((0, nf_o), dtype=np.int16),
            nf_o,
        )

    tot = sum(len(c) for c in out_c)
    new_nfe = nf_e + (3 if p_nxt == 0 else 0)
    new_nfo = nf_o + (3 if p_nxt == 1 else 0)
    FE = np.full((tot, new_nfe), -1, dtype=np.int16)
    FO = np.full((tot, new_nfo), -1, dtype=np.int16)
    pos = 0
    for (fe_a, nfe_a), (fo_a, nfo_a) in zip(out_fe, out_fo):
        k = len(fe_a)
        FE[pos : pos + k, :nfe_a] = fe_a
        FO[pos : pos + k, :nfo_a] = fo_a
        pos += k
    return (
        np.concatenate(out_c),
        np.concatenate(out_x),
        np.concatenate(out_y),
        np.concatenate(out_d),
        FE,
        new_nfe,
        FO,
        new_nfo,
    )


def build_weitz_srl_quotient(M):
    """Build and verify the lossless (d_alive, d_tot) equitable quotient at depth M."""
    t0 = time.time()
    check(4 <= M <= 28, "Invalid history depth M")
    codes = np.array([0], dtype=np.uint64)
    xs = np.array([0], dtype=np.int16)
    ys = np.array([0], dtype=np.int16)
    ds = np.array([0], dtype=np.int8)
    f_even = np.array([[OFF * STRIDE + OFF]], dtype=np.int16)
    f_odd = np.array([[(-1 + OFF) * STRIDE + OFF]], dtype=np.int16)
    nf_e, nf_o = 1, 1

    sp = min(M, 9)
    for st in range(sp):
        codes, xs, ys, ds, f_even, nf_e, f_odd, nf_o = expand_srl_parity(
            codes, xs, ys, ds, f_even, nf_e, f_odd, nf_o, st
        )

    ac, am = [], []
    p_leaf = 1 - (M & 1)
    for s0 in range(0, len(codes), 256):
        c = codes[s0 : s0 + 256]
        x = xs[s0 : s0 + 256]
        y = ys[s0 : s0 + 256]
        d = ds[s0 : s0 + 256]
        fe = f_even[s0 : s0 + 256]
        fo = f_odd[s0 : s0 + 256]
        nfe_i, nfo_i = nf_e, nf_o
        for st in range(sp, M):
            c, x, y, d, fe, nfe_i, fo, nfo_i = expand_srl_parity(
                c, x, y, d, fe, nfe_i, fo, nfo_i, st
            )
            if len(c) == 0:
                break
        if len(c) == 0:
            continue
        check(bool(np.all((np.abs(x) < OFF - 2) & (np.abs(y) < OFF - 2))), "Walk coordinate overflow")
        cur = (x + OFF).astype(np.int16) * STRIDE + (y + OFF).astype(np.int16)
        f_chk = fo[:, :nfo_i] if p_leaf == 1 else fe[:, :nfe_i]
        mk = np.zeros(len(c), dtype=np.uint8)
        for mv in (0, 1, 2):
            nd = (d + DD[mv]) & 3
            nc = cur + DCELL[nd]
            mk |= (~np.any(f_chk == nc[:, None], axis=1)).astype(np.uint8) << mv
        ac.append(c)
        am.append(mk)
    del codes, xs, ys, ds, f_even, f_odd

    C = np.concatenate(ac)
    MK = np.concatenate(am)
    del ac, am
    ord_i = np.argsort(C)
    C = C[ord_i]
    MK = MK[ord_i]
    del ord_i
    n = len(C)
    check(n > 0 and bool(np.all(C[1:] > C[:-1])), "History codes not strictly sorted")

    mask_M = (np.uint64(1) << np.uint64(2 * M)) - np.uint64(1)
    dst = np.full((n, 3), -1, dtype=np.int32)
    for mv in (0, 1, 2):
        ok = np.where((MK & (1 << mv)) != 0)[0]
        nxt = ((C[ok] << np.uint64(2)) | np.uint64(mv)) & mask_M
        idx = np.searchsorted(C, nxt)
        check(bool(np.all((idx < n) & (C[np.minimum(idx, n - 1)] == nxt))), "Suffix transition lookup failed")
        dst[ok, mv] = idx
    del C, MK

    # Record total legal SAW degree d_tot BEFORE pruning finite dead-end subtrees.
    dtot_all = np.sum(dst >= 0, axis=1).astype(np.int8)
    alive = dtot_all > 0
    prune_rounds = 0
    while True:
        bad = (dst >= 0) & (~alive[np.maximum(dst, 0)])
        if not np.any(bad):
            break
        dst[bad] = -1
        alive_new = np.any(dst >= 0, axis=1)
        prune_rounds += 1
        if np.array_equal(alive, alive_new):
            break
        alive = alive_new
    ids = np.where(alive)[0]
    check(len(ids) > 0, "No alive states survived pruning")
    remap = np.full(n, -1, dtype=np.int32)
    remap[ids] = np.arange(len(ids), dtype=np.int32)
    dst_a = np.where(dst[ids] >= 0, remap[np.maximum(dst[ids], 0)], -1)
    dtot_a = dtot_all[ids].astype(np.int32)
    del dst, dtot_all, alive, remap, ids

    m = len(dst_a)
    cls = np.sum(dst_a >= 0, axis=1).astype(np.int32) * 4 + dtot_a
    _, first_idx, cls = np.unique(cls, return_index=True, return_inverse=True)
    cls = cls.astype(np.int32)
    n_cls = len(first_idx)
    void16 = np.dtype((np.void, 16))
    while True:
        c_ch = np.where(dst_a >= 0, cls[np.maximum(dst_a, 0)] + 1, 0).astype(np.uint64)
        c_ch.sort(axis=1)
        if n_cls < 65534:
            keys64 = (
                (cls.astype(np.uint64) << np.uint64(48))
                | (c_ch[:, 0] << np.uint64(32))
                | (c_ch[:, 1] << np.uint64(16))
                | c_ch[:, 2]
            )
            _, first_idx, inv = np.unique(keys64, return_index=True, return_inverse=True)
        else:
            keys = np.empty((m, 2), dtype=np.uint64)
            keys[:, 0] = (cls.astype(np.uint64) << np.uint64(32)) | c_ch[:, 0]
            keys[:, 1] = (c_ch[:, 1] << np.uint64(32)) | c_ch[:, 2]
            _, first_idx, inv = np.unique(keys.view(void16).ravel(), return_index=True, return_inverse=True)
            del keys
        cls = inv.astype(np.int32)
        if len(first_idx) == n_cls:
            break
        n_cls = len(first_idx)

    # Rigorous lossless equitable-quotient verification across every alive state.
    check(bool(np.array_equal(cls[first_idx], np.arange(n_cls, dtype=np.int32))), "Quotient indexing mismatch")
    q_dst = np.where(dst_a[first_idx] >= 0, cls[np.maximum(dst_a[first_idx], 0)], -1)
    q_dtot = dtot_a[first_idx]
    check(bool(np.array_equal(dtot_a, q_dtot[cls])), "Equitable quotient violated d_tot invariance")
    all_ch = np.where(dst_a >= 0, cls[np.maximum(dst_a, 0)] + 1, 0)
    all_ch.sort(axis=1)
    rep_ch = np.where(q_dst >= 0, q_dst + 1, 0)
    rep_ch.sort(axis=1)
    check(bool(np.array_equal(all_ch, rep_ch[cls])), "Equitable quotient violated child multiset invariance")
    del dst_a, dtot_a, cls, all_ch, rep_ch
    gc.collect()

    q_adj = [[int(j) for j in row if j >= 0] for row in q_dst]
    groups = {}
    for i, r in enumerate(q_adj):
        check(1 <= len(r) <= int(q_dtot[i]) <= 3, "Invalid alive/total degree on quotient state")
        groups.setdefault((len(r), int(q_dtot[i])), []).append((i, r))
    grp_arr = {
        k: (
            np.array([i for i, _ in v], dtype=np.int32),
            np.array([r for _, r in v], dtype=np.int32),
        )
        for k, v in sorted(groups.items())
    }
    print(
        f"[Lower M={M}] raw={n:,}, alive={m:,}, eq={n_cls:,}, prune={prune_rounds} ({time.time()-t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    return q_adj, q_dtot, grp_arr


def exact_concave_hull_int(U_int, start_k):
    """In-place exact integer upper concave hull on columns start_k..K."""
    sub = U_int[:, start_k:]
    L = sub.shape[1]
    if L <= 2:
        return
    for w in (32, 16, 8, 4, 2, 1):
        if 2 * w < L:
            np.maximum(sub[:, w:-w], (sub[:, :-2 * w] + sub[:, 2 * w :] + 1) // 2, out=sub[:, w:-w])
        if 3 * w < L:
            a, b = sub[:, :-3 * w], sub[:, 3 * w :]
            np.maximum(sub[:, w : -2 * w], (2 * a + b + 2) // 3, out=sub[:, w : -2 * w])
            np.maximum(sub[:, 2 * w : -w], (a + 2 * b + 2) // 3, out=sub[:, 2 * w : -w])
    for _ in range(12):
        bad = np.any(sub[:, 2:] - 2 * sub[:, 1:-1] + sub[:, :-2] > 0, axis=1)
        if not np.any(bad):
            return
        idx = np.where(bad)[0]
        if len(idx) < 400:
            break
        s = sub[idx]
        for w in (1, 2, 4, 1, 1):
            if 2 * w < L:
                np.maximum(s[:, w:-w], (s[:, :-2 * w] + s[:, 2 * w :] + 1) // 2, out=s[:, w:-w])
        sub[idx] = s
    bad = np.any(sub[:, 2:] - 2 * sub[:, 1:-1] + sub[:, :-2] > 0, axis=1)
    for i in np.where(bad)[0]:
        row = sub[i]
        hx = [0]
        hy = [int(row[0])]
        for x in range(1, L):
            y = int(row[x])
            while len(hx) >= 2 and (hx[-1] - hx[-2]) * (y - hy[-2]) >= (hy[-1] - hy[-2]) * (x - hx[-2]):
                hx.pop()
                hy.pop()
            hx.append(x)
            hy.append(y)
        for seg in range(len(hx) - 1):
            xa, ya = hx[seg], hy[seg]
            xb, yb = hx[seg + 1], hy[seg + 1]
            dx = xb - xa
            for x in range(xa + 1, xb):
                num = ya * dx + (yb - ya) * (x - xa)
                row[x] = (num + dx - 1) // dx if num >= 0 else -((-num) // dx)
    while True:
        bad = np.any(sub[:, 2:] - 2 * sub[:, 1:-1] + sub[:, :-2] > 0, axis=1)
        if not np.any(bad):
            break
        idx = np.where(bad)[0]
        s = sub[idx]
        np.maximum(s[:, 1:-1], (s[:, :-2] + s[:, 2:] + 1) // 2, out=s[:, 1:-1])
        sub[idx] = s


def sup_merge_exact(U_list, kmin_list, K, verify=False):
    """Exact int64 Minkowski sup-convolution of d concave piecewise-linear arrays."""
    m = U_list[0].shape[0]
    d = len(U_list)
    row_ar = np.arange(m)
    s_min = np.zeros(m, dtype=np.int32)
    base_val = np.zeros(m, dtype=np.int64)
    end_val = np.zeros(m, dtype=np.int64)
    slope_blocks = []
    cols = np.arange(K, dtype=np.int32)[None, :]
    for U, km in zip(U_list, kmin_list):
        s_min += km
        base_val += U[row_ar, km]
        end_val += U[:, K]
        slope_blocks.append(np.where(cols >= km[:, None], U[:, 1:] - U[:, :-1], NEG_SLOPE))
    all_slopes = np.concatenate(slope_blocks, axis=1)
    all_slopes.sort(axis=1)
    desc = all_slopes[:, ::-1]
    valid_len = d * K - s_min
    j_idx = np.arange(d * K, dtype=np.int32)[None, :]
    in_dom = j_idx < valid_len[:, None]
    if verify:
        check(bool(np.all(np.where(in_dom, desc > NEG_SLOPE // 2, desc == NEG_SLOPE))), "Slope partition mismatch")
        if d * K >= 2:
            both_in = j_idx[:, 1:] < valid_len[:, None]
            check(bool(np.all(~both_in | (desc[:, 1:] <= desc[:, :-1]))), "Merged slopes not descending")
    desc_clean = np.where(in_dom, desc, np.int64(0))
    csum = np.empty((m, d * K + 1), dtype=np.int64)
    csum[:, 0] = base_val
    np.cumsum(desc_clean, axis=1, out=csum[:, 1:])
    csum[:, 1:] += base_val[:, None]
    if verify:
        check(bool(np.all(csum[row_ar, valid_len] == end_val)), "Sup-merge endpoint sum mismatch")
    src_col = np.arange(d * K + 1, dtype=np.int32)[None, :] - s_min[:, None]
    return np.where(src_col >= 0, csum[row_ar[:, None], np.maximum(src_col, 0)], NEG_INF), s_min


def conv_dead_exact(M_al, n_sel, n_dead, K):
    """Exact int64 sup-convolution of concave M_al with n_dead dead-end shifts in [0, K]."""
    if n_dead == 0:
        return M_al
    m = M_al.shape[0]
    W = n_dead * K
    L_out = (n_sel + n_dead) * K + 1
    p = np.argmax(M_al, axis=1).astype(np.int32)
    s = np.arange(L_out, dtype=np.int32)[None, :]
    src = np.where(s <= p[:, None], s, np.where(s <= (p[:, None] + W), p[:, None], s - W))
    return M_al[np.arange(m)[:, None], src]


def make_interval_consts_and_boxes(q_adj, q_dt, la_f, lb_f, K, regime_a=False, box_rounds=24):
    """Outward-rounded 50-digit mpmath.iv grid constants and per-state active-tree boxes."""
    la_iv = iv.mpf(la_f.numerator) / iv.mpf(la_f.denominator)
    lb_iv = iv.mpf(lb_f.numerator) / iv.mpf(lb_f.denominator)
    den = 1000000
    log1_lb = iv.log(1 + lb_iv)
    num = iv_ceil_int(log1_lb * den / K) + 1
    Delta_f = Fraction(num, den)
    Delta_iv = iv.mpf(num) / iv.mpf(den)
    check(bool((K * Delta_iv).a > log1_lb.b), "K*Delta failed to exceed log(1 + lam_b)")

    km1_dict = {}
    for dt in (1, 2, 3):
        ymin_iv = iv.log(1 + la_iv / ((1 + lb_iv) ** dt))
        km = iv_floor_int(ymin_iv / Delta_iv)
        check(km >= 1 and bool((km * Delta_iv).b <= ymin_iv.a), f"Invalid km1={km} for dt={dt}")
        km1_dict[dt] = km

    ck_hi = None
    if regime_a:
        ck_list = []
        for k in range(K):
            y_next = (k + 1) * Delta_iv
            c_iv = 1 - Delta_iv / (iv.exp(y_next) - 1)
            check(bool(c_iv.a > 0 and c_iv.b < 1), "Invalid Regime A monotonicity constant")
            ck_list.append(iv_ceil_int(c_iv * B_C))
        ck_hi = np.array(ck_list, dtype=np.int64)

    L_lo, U_hi, kmR_arr, kxR_arr = None, None, None, None
    if not regime_a:
        n = len(q_dt)
        L_lo = np.zeros(n, dtype=np.int64)
        U_hi = np.full(n, iv_ceil_int(log1_lb * B_C), dtype=np.int64)
        ch_pad = np.full((n, 3), -1, dtype=np.int32)
        for i, chs in enumerate(q_adj):
            for j, c in enumerate(chs):
                ch_pad[i, j] = c
        valid_ch = ch_pad >= 0
        safe_ch = np.maximum(ch_pad, 0)
        pow_1_lb = {dt: (1 + lb_iv) ** (dt - 1) for dt in (1, 2, 3)}

        for _ in range(box_rounds):
            c_L = np.where(valid_ch, L_lo[safe_ch], np.int64(1 << 60))
            min_cL = np.min(c_L, axis=1)
            c_U = np.where(valid_ch, U_hi[safe_ch], np.int64(-1))
            max_cU = np.max(c_U, axis=1)

            uniq_L, inv_L = np.unique(min_cL, return_inverse=True)
            U_vals = np.empty(len(uniq_L), dtype=np.int64)
            for idx_u, l_val in enumerate(uniq_L):
                l_iv = iv.mpf(int(l_val)) / iv.mpf(B_C)
                U_vals[idx_u] = iv_ceil_int(iv.log(1 + lb_iv * iv.exp(-l_iv)) * B_C)
            U_new = np.minimum(U_hi, U_vals[inv_L])

            pair_key = q_dt.astype(np.int64) * (1 << 32) + max_cU
            uniq_P, inv_P = np.unique(pair_key, return_inverse=True)
            L_vals = np.empty(len(uniq_P), dtype=np.int64)
            for idx_p, pk in enumerate(uniq_P):
                dt = int(pk >> 32)
                u_val = int(pk & ((1 << 32) - 1))
                u_iv = iv.mpf(u_val) / iv.mpf(B_C)
                L_vals[idx_p] = iv_floor_int(iv.log(1 + la_iv / (pow_1_lb[dt] * iv.exp(u_iv))) * B_C)
            L_new = np.maximum(L_lo, L_vals[inv_P])

            if np.array_equal(L_new, L_lo) and np.array_equal(U_new, U_hi):
                break
            L_lo, U_hi = L_new, U_new

        check(bool(np.all(L_lo < U_hi)), "Empty state box after interval induction")
        uniq_L, inv_L = np.unique(L_lo, return_inverse=True)
        km_vals = np.empty(len(uniq_L), dtype=np.int32)
        for idx_u, l_val in enumerate(uniq_L):
            l_iv = iv.mpf(int(l_val)) / iv.mpf(B_C)
            km = iv_floor_int(l_iv / Delta_iv)
            check(km >= 1 and bool((km * Delta_iv).b <= l_iv.a), f"Invalid kmR={km}")
            km_vals[idx_u] = km
        kmR_arr = km_vals[inv_L]

        uniq_U, inv_U = np.unique(U_hi, return_inverse=True)
        kx_vals = np.empty(len(uniq_U), dtype=np.int32)
        for idx_u, u_val in enumerate(uniq_U):
            u_iv = iv.mpf(int(u_val)) / iv.mpf(B_C)
            kx = min(K, iv_ceil_int(u_iv / Delta_iv))
            check(bool((kx * Delta_iv).a >= u_iv.b), f"Invalid kxR={kx}")
            kx_vals[idx_u] = kx
        kxR_arr = np.maximum(kx_vals[inv_U], kmR_arr + 1)

    log_la = iv.log(la_iv)
    log_lb = iv.log(lb_iv)
    sub_by_k = {}
    n_sub = 0
    for k in range(km1_dict[3], K):
        y0 = k * Delta_iv
        y1 = (k + 1) * Delta_iv
        span_S_iv = ((log_lb - iv.log(iv.exp(y0) - 1)) - (log_lb - iv.log(iv.exp(y1) - 1))) / Delta_iv
        span_S = float(span_S_iv.b)
        if span_S > 16.0:
            m_sub = 32
        elif span_S > 8.5:
            m_sub = 16
        elif span_S > 4.5:
            m_sub = 8
        elif span_S > 2.4:
            m_sub = 4
        elif span_S > 1.2:
            m_sub = 2
        else:
            m_sub = 1
        h_iv = Delta_iv / m_sub
        lst = []
        for r in range(m_sub):
            yL = y0 + r * h_iv
            yR = y0 + (r + 1) * h_iv
            ym = y0 + (r + iv.mpf("0.5")) * h_iv
            eym = iv.exp(ym)
            slope_a = (h_iv / Delta_iv) * (eym / (eym - 1))
            Sam = (log_la - iv.log(eym - 1)) / Delta_iv
            SaR = Sam - iv.mpf("0.5") * slope_a
            SaR_lo = iv_floor_int(SaR * B_C)
            if SaR_lo > 3 * K * B_C:
                continue
            em = iv.exp(-ym)
            p1_iv = h_iv * em
            p0_iv = (1 - em) - iv.mpf("0.5") * p1_iv
            check(bool(p0_iv.a > 0 and p1_iv.a > 0), "Non-positive p tangent bound")
            SbL = (log_lb - iv.log(iv.exp(yL) - 1)) / Delta_iv
            SbR = (log_lb - iv.log(iv.exp(yR) - 1)) / Delta_iv
            SaL = Sam + iv.mpf("0.5") * slope_a
            SbL_hi = iv_ceil_int(SbL * B_C)
            SbR_hi = iv_ceil_int(SbR * B_C)
            SaL_lo = iv_floor_int(SaL * B_C)
            lst.append({
                "k": k,
                "r": r,
                "m_sub": m_sub,
                "yL_lo": iv_floor_int(yL * B_C),
                "yR_hi": iv_ceil_int(yR * B_C),
                "p0_hi": iv_ceil_int(p0_iv * B_C),
                "p1_hi": iv_ceil_int(p1_iv * B_C),
                "SbL_hi": SbL_hi,
                "SbR_hi": SbR_hi,
                "SaL_lo": SaL_lo,
                "SaR_lo": SaR_lo,
                "Smid_b_fl": (SbL_hi + SbR_hi) // (2 * B_C),
                "Smid_a_fl": (SaL_lo + SaR_lo) // (2 * B_C),
            })
            n_sub += 1
        if lst:
            sub_by_k[k] = lst
    return Delta_f, km1_dict, L_lo, U_hi, kmR_arr, kxR_arr, sub_by_k, n_sub, ck_hi


def pick_tangent_exact(Mt, act_pos, smin_sub, s_max_lim, p_pk, c, strict_check=False):
    """Exact integer peak-aware tangent upper bound M(S) <= (M0_B + dM_B * t) / B_C."""
    SbL_hi, SbR_hi = c["SbL_hi"], c["SbR_hi"]
    SaL_lo, SaR_lo = c["SaL_lo"], c["SaR_lo"]
    left_of_pk = (SbL_hi <= p_pk * B_C) & (p_pk > smin_sub)
    right_of_pk = (SaR_lo >= p_pk * B_C) & (p_pk < s_max_lim)
    s_b = np.clip(c["Smid_b_fl"], smin_sub, np.maximum(smin_sub, p_pk - 1))
    s_a = np.clip(c["Smid_a_fl"], np.minimum(p_pk, s_max_lim - 1), s_max_lim - 1)
    s_star = np.where(left_of_pk, s_b, np.where(right_of_pk, s_a, p_pk))
    is_flat = ~(left_of_pk | right_of_pk)
    Ms = Mt[act_pos, s_star]
    s_next = np.minimum(s_star + 1, s_max_lim)
    Ms_next = Mt[act_pos, s_next]
    dM = np.where(is_flat, np.int64(0), Ms_next - Ms)
    if strict_check:
        check(bool(np.all(Ms > 0)), "Invalid Ms <= 0 in tangent lookup")
        check(bool(np.all(is_flat | (Ms_next > 0))), "Invalid Ms_next <= 0 in tangent lookup")
        if np.any(left_of_pk):
            check(bool(np.all(dM[left_of_pk] >= 0)), "Expected dM >= 0 left of peak")
        if np.any(right_of_pk):
            check(bool(np.all(dM[right_of_pk] <= 0)), "Expected dM <= 0 right of peak")
    pos_dM = dM >= 0
    SL = np.where(pos_dM, SbL_hi, SaL_lo)
    SR = np.where(pos_dM, SbR_hi, SaR_lo)
    M0_B = np.int64(B_C) * Ms + dM * (SL - s_star.astype(np.int64) * np.int64(B_C))
    dM_B = dM * (SR - SL)
    return M0_B, dM_B


def verify_quad_exact(U_grp, Mt, act_pos, smin_sub, s_max_lim, p_pk, c):
    """Exact int64 + arbitrary-precision Python int proof that Q(t) <= 0 on [0, 1]."""
    k_knot = c["k"]
    r_sub = c["r"]
    m_sub = c["m_sub"]
    p0 = c["p0_hi"]
    p1 = c["p1_hi"]
    uL_i = U_grp[act_pos, k_knot]
    uR_i = U_grp[act_pos, k_knot + 1]
    u0_m = uL_i * np.int64(m_sub - r_sub) + uR_i * np.int64(r_sub)
    du_m = uR_i - uL_i
    M0_B, dM_B = pick_tangent_exact(Mt, act_pos, smin_sub, s_max_lim, p_pk, c, strict_check=True)
    # Explicit int64 overflow guards (all intermediate products strictly < 2^62 < int64 max).
    check(m_sub * (p0 + p1) < (1 << 23), "p overflow guard triggered")
    check(int(np.max(np.abs(M0_B))) < (1 << 40) and int(np.max(np.abs(dM_B))) < (1 << 40), "M overflow guard")
    check(int(np.max(np.abs(u0_m))) < (1 << 26) and int(np.max(np.abs(du_m))) < (1 << 26), "u overflow guard")
    Ai = np.int64(m_sub * p1) * dM_B
    Bi = np.int64(m_sub * p0) * dM_B + np.int64(m_sub * p1) * M0_B - np.int64(B2_STRICT) * du_m
    Ci = np.int64(m_sub * p0) * M0_B - np.int64(B2_STRICT) * u0_m
    nf = int(np.sum((Ci > 0) | (Ai + Bi + Ci > 0)))
    if nf > 0:
        return nf
    v_idx = np.where((Ai < 0) & (Bi > 0) & (Bi + 2 * Ai < 0))[0]
    for vi in v_idx:
        if int(Bi[vi]) ** 2 > 4 * int(Ai[vi]) * int(Ci[vi]):
            return 1
    return 0


def verify_regime_a_exact(U_int, grp_arr, km1_dict, sub_by_k, ck_hi, K):
    """Exact integer verification of Regime A covering all lambda' in (0, lam_0]."""
    if not np.all(U_int > 0):
        return -1
    if not np.all(U_int[:, 2:] - 2 * U_int[:, 1:-1] + U_int[:, :-2] <= 0):
        return -2
    if not np.all(np.int64(B_C) * U_int[:, :-1] >= ck_hi[None, :] * U_int[:, 1:]):
        return -3
    for (da, _dt), (idxs, chs) in grp_arr.items():
        U_chs = [U_int[chs[:, a]] for a in range(da)]
        zeros = np.zeros(len(idxs), dtype=np.int32)
        Mt = U_chs[0] if da == 1 else sup_merge_exact(U_chs, [zeros] * da, K, verify=True)[0]
        check(bool(np.all(Mt[:, 2:] - 2 * Mt[:, 1:-1] + Mt[:, :-2] <= 0)), "Sup-convolution lost concavity")
        s_max_lim = da * K
        p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
        U_grp = U_int[idxs]
        act_pos = np.arange(len(idxs), dtype=np.int32)
        for k_knot in range(km1_dict[da], K):
            if k_knot not in sub_by_k:
                continue
            for c in sub_by_k[k_knot]:
                if c["SaR_lo"] > s_max_lim * B_C or c["SbL_hi"] < 0:
                    continue
                nf = verify_quad_exact(U_grp, Mt, act_pos, zeros, s_max_lim, p_pk_all, c)
                if nf > 0:
                    return nf
    return 0


def solve_and_certify_regime_a(q_adj, q_dt, grp_arr, lam0_f, K):
    """Propose and strictly certify a Regime A potential on (0, lam0_f]."""
    t0 = time.time()
    n = len(q_dt)
    Delta_f, km1_dict, _, _, _, _, sub_by_k, n_sub, ck_hi = make_interval_consts_and_boxes(
        q_adj, q_dt, lam0_f, lam0_f, K, regime_a=True
    )
    Delta = float(Delta_f)
    ys = np.arange(K + 1, dtype=np.float64) * Delta
    ps = 1.0 - np.exp(-ys)
    ck_f = ck_hi.astype(np.float64) / float(B_C)
    base_u = np.sqrt(ys + 0.08)
    U_int = np.maximum(
        100,
        np.ceil(np.repeat(base_u[None, :], n, axis=0) * (U_SCALE / float(np.max(base_u)))).astype(np.int64),
    )
    for k in range(K - 1, -1, -1):
        U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
    exact_concave_hull_int(U_int, 0)

    lam0 = float(lam0_f)
    S_req = np.full(K + 1, 1e9)
    for k in range(1, K + 1):
        S_req[k] = math.log(lam0 / math.expm1(ys[k])) / Delta
    valid_k = {}
    for da in (1, 2, 3):
        lst = []
        for k in range(km1_dict[da], K + 1):
            if -1.0 <= S_req[k] <= da * K + 1.0:
                s = min(max(0.0, S_req[k]), float(da * K))
                i0 = min(int(math.floor(s)), da * K - 1)
                lst.append((k, i0, s - i0))
        valid_k[da] = lst

    for it in range(42):
        nu = np.zeros((n, K + 1), dtype=np.float64)
        for (da, _dt), (idxs, chs) in grp_arr.items():
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            zeros = np.zeros(len(idxs), dtype=np.int32)
            Mt = U_chs[0] if da == 1 else sup_merge_exact(U_chs, [zeros] * da, K)[0]
            for k, i0, fr in valid_k[da]:
                nu[idxs, k] = ps[k] * ((1.0 - fr) * Mt[:, i0] + fr * Mt[:, i0 + 1])
        for k in range(K - 1, -1, -1):
            nu[:, k] = np.maximum(nu[:, k], ck_f[k] * nu[:, k + 1])
        rho_w = float(np.max(nu)) / float(np.max(U_int))
        U_blend = 0.25 * U_int.astype(np.float64) + 0.75 * (nu / max(rho_w, 1e-9))
        U_int = np.maximum(100, np.ceil(U_blend * (U_SCALE / float(np.max(U_blend)))).astype(np.int64))
        for k in range(K - 1, -1, -1):
            U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
        if it % 9 == 8:
            exact_concave_hull_int(U_int, 0)

    gamma = 0.9995
    for pit in range(25):
        NU_req = np.zeros((n, K + 1), dtype=np.float64)
        max_r = 0.0
        for (da, _dt), (idxs, chs) in grp_arr.items():
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            zeros = np.zeros(len(idxs), dtype=np.int32)
            Mt = U_chs[0] if da == 1 else sup_merge_exact(U_chs, [zeros] * da, K)[0]
            s_max_lim = da * K
            p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
            U_grp = U_int[idxs].astype(np.float64)
            nu_grp = np.zeros((len(idxs), K + 1), dtype=np.float64)
            km = km1_dict[da]
            int_reqs = {k: [] for k in range(km, K)}
            act_pos = np.arange(len(idxs), dtype=np.int32)
            for k_knot in range(km, K):
                if k_knot not in sub_by_k:
                    continue
                for c in sub_by_k[k_knot]:
                    if c["SaR_lo"] > s_max_lim * B_C or c["SbL_hi"] < 0:
                        continue
                    r_sub, m_sub = c["r"], c["m_sub"]
                    uL_k, uR_k = U_grp[:, k_knot], U_grp[:, k_knot + 1]
                    u0f = (uL_k * (m_sub - r_sub) + uR_k * r_sub) / m_sub
                    duf = (uR_k - uL_k) / m_sub
                    M0_B, dM_B = pick_tangent_exact(Mt, act_pos, zeros, s_max_lim, p_pk_all, c)
                    M0f, dMf = M0_B.astype(np.float64) / B_C, dM_B.astype(np.float64) / B_C
                    p0f, p1f = c["p0_hi"] / B_C, c["p1_hi"] / B_C
                    v0 = p0f * M0f
                    v1 = (p0f + p1f) * (M0f + dMf)
                    vm = (p0f + 0.5 * p1f) * (M0f + 0.5 * dMf)
                    mr = float(np.max(np.maximum(np.maximum(v0 / u0f, v1 / (u0f + duf)), vm / (u0f + 0.5 * duf))))
                    if mr > max_r:
                        max_r = mr
                    if r_sub == 0:
                        nu_grp[:, k_knot] = np.maximum(nu_grp[:, k_knot], v0)
                    else:
                        int_reqs[k_knot].append((r_sub / m_sub, v0))
                    if r_sub == m_sub - 1:
                        nu_grp[:, k_knot + 1] = np.maximum(nu_grp[:, k_knot + 1], v1)
                    else:
                        int_reqs[k_knot].append(((r_sub + 1.0) / m_sub, v1))
                    int_reqs[k_knot].append(((r_sub + 0.5) / m_sub, vm))
            for k in range(K - 1, -1, -1):
                nu_grp[:, k] = np.maximum(nu_grp[:, k], ck_f[k] * nu_grp[:, k + 1])
            exc = np.zeros((len(idxs), K), dtype=np.float64)
            for k_knot, reqs in int_reqs.items():
                if not reqs:
                    continue
                nuL, nuR = nu_grp[:, k_knot], nu_grp[:, k_knot + 1]
                for s_fr, v_req in reqs:
                    exc[:, k_knot] = np.maximum(exc[:, k_knot], v_req - ((1.0 - s_fr) * nuL + s_fr * nuR))
            lift = np.zeros((len(idxs), K + 1), dtype=np.float64)
            lift[:, :-1] = exc
            lift[:, 1:] = np.maximum(lift[:, 1:], exc)
            nu_grp += lift
            NU_req[idxs] = nu_grp

        if max_r < 0.99998:
            nf = verify_regime_a_exact(U_int, grp_arr, km1_dict, sub_by_k, ck_hi, K)
            if nf == 0:
                print(
                    f"  [Regime A] CERTIFIED (0, {lam0_f}] K={K} (n_sub={n_sub}): "
                    f"nf=0, max_r={max_r:.6f} (pit={pit}, {time.time()-t0:.2f}s)",
                    file=sys.stderr,
                    flush=True,
                )
                return
        rho_est = float(np.max(NU_req)) / float(np.max(U_int))
        if pit < 5:
            U_blend = 0.25 * U_int.astype(np.float64) + 0.75 * (NU_req / max(rho_est, 1e-9))
            U_int = np.maximum(100, np.ceil(U_blend * (U_SCALE / float(np.max(U_blend)))).astype(np.int64))
        else:
            U_int = np.maximum(U_int, np.ceil(NU_req / gamma).astype(np.int64))
            if int(np.max(U_int)) > (1 << 20):
                U_int = np.maximum(100, np.ceil(U_int * (U_SCALE / float(np.max(U_int)))).astype(np.int64))
        for k in range(K - 1, -1, -1):
            U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
        exact_concave_hull_int(U_int, 0)
        for _ in range(3):
            if np.all(np.int64(B_C) * U_int[:, :-1] >= ck_hi[None, :] * U_int[:, 1:]):
                break
            for k in range(K - 1, -1, -1):
                U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
            exact_concave_hull_int(U_int, 0)
    raise RuntimeError(f"Failed to certify Regime A (0, {lam0_f}]")


def verify_regime_b_box_exact(U_int, dt_arr, grp_arr, km1_dict, km1_arr, L_lo, U_hi, kmR_arr, kxR_arr, sub_by_k, K):
    """Exact integer verification of Regime B on [lam_a, lam_b] using 50-digit [L_R, U_R] state boxes."""
    cols_K = np.arange(K + 1, dtype=np.int32)[None, :]
    for dt in (1, 2, 3):
        rows = np.where(dt_arr == dt)[0]
        if len(rows):
            sub = U_int[rows, km1_dict[dt] :]
            if not np.all(sub > 0):
                return -1
            if sub.shape[1] >= 3 and not np.all(sub[:, 2:] - 2 * sub[:, 1:-1] + sub[:, :-2] <= 0):
                return -2

    for (da, dt), (idxs, chs) in grp_arr.items():
        n_dead = dt - da
        U_chs = [U_int[chs[:, a]] for a in range(da)]
        km1_chs = [km1_arr[chs[:, a]] for a in range(da)]
        kmR_chs = [kmR_arr[chs[:, a]] for a in range(da)]
        U_grp = U_int[idxs]
        L_grp = L_lo[idxs]
        Uhi_grp = U_hi[idxs]
        km_grp = kmR_arr[idxs]
        kx_grp = kxR_arr[idxs]
        k_lo_g = int(np.min(km_grp))
        k_hi_g = int(np.max(kx_grp))

        for bm in range(1, 1 << da):
            sel = [a for a in range(da) if (bm & (1 << a))]
            if len(sel) == 1:
                a0 = sel[0]
                Ma = np.where(cols_K >= kmR_chs[a0][:, None], U_chs[a0], NEG_INF)
                smin_a = kmR_chs[a0]
            else:
                Ma, smin_1 = sup_merge_exact([U_chs[a] for a in sel], [km1_chs[a] for a in sel], K, verify=True)
                smin_tight = np.minimum.reduce([kmR_chs[a] + (smin_1 - km1_chs[a]) for a in sel])
                cols_M = np.arange(Ma.shape[1], dtype=np.int32)[None, :]
                Ma = np.where(cols_M >= smin_tight[:, None], Ma, NEG_INF)
                smin_a = smin_tight
            Mt = conv_dead_exact(Ma, len(sel), n_dead, K)
            s_max_lim = (len(sel) + n_dead) * K
            p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
            check(bool(np.all((p_pk_all >= smin_a) & (p_pk_all <= s_max_lim))), "Peak out of valid domain")

            for k_knot in range(k_lo_g, k_hi_g):
                if k_knot not in sub_by_k:
                    continue
                in_knot = (k_knot >= km_grp) & (k_knot < kx_grp)
                if not np.any(in_knot):
                    continue
                for c in sub_by_k[k_knot]:
                    if c["SaR_lo"] > s_max_lim * B_C:
                        continue
                    active = (
                        in_knot
                        & (c["yR_hi"] >= L_grp)
                        & (c["yL_lo"] <= Uhi_grp)
                        & (c["SbL_hi"] >= smin_a * B_C)
                    )
                    if not np.any(active):
                        continue
                    act_pos = np.where(active)[0]
                    nf = verify_quad_exact(U_grp, Mt, act_pos, smin_a[act_pos], s_max_lim, p_pk_all[act_pos], c)
                    if nf > 0:
                        return nf
    return 0


def solve_and_certify_regime_b_box(
    q_adj, q_dt, grp_arr, la_f, lb_f, K, gamma, u_prev=None, K_prev=None, Delta_prev=None, n_align=6, max_pit=28
):
    """Propose and strictly certify a Regime B potential on [la_f, lb_f]."""
    t0 = time.time()
    n = len(q_dt)
    Delta_f, km1_dict, L_lo, U_hi, kmR_arr, kxR_arr, sub_by_k, n_sub, _ = make_interval_consts_and_boxes(
        q_adj, q_dt, la_f, lb_f, K, regime_a=False, box_rounds=24
    )
    km1_arr = np.array([km1_dict[int(d)] for d in q_dt], dtype=np.int32)
    Delta = float(Delta_f)
    cols_K = np.arange(K + 1, dtype=np.int32)[None, :]
    ys = np.arange(K + 1, dtype=np.float64) * Delta
    ps = 1.0 - np.exp(-ys)

    if u_prev is None:
        U_int = np.maximum(
            100,
            np.ceil(np.repeat(np.sqrt(np.maximum(ps, 1e-6))[None, :], n, axis=0) * U_SCALE).astype(np.int64),
        )
        U_int[:, 0] = 0
        for dt in (1, 2, 3):
            rows = np.where(q_dt == dt)[0]
            if len(rows):
                sub = U_int[rows]
                exact_concave_hull_int(sub, km1_dict[dt])
                U_int[rows] = sub
            if km1_dict[dt] > 1:
                U_int[q_dt == dt, 1 : km1_dict[dt]] = 0
        Sa_k, Sb_k = np.full(K + 1, 1e9), np.full(K + 1, 1e9)
        la_fl, lb_fl = float(la_f), float(lb_f)
        for k in range(1, K + 1):
            em1 = math.expm1(ys[k])
            Sa_k[k] = math.log(la_fl / em1) / Delta
            Sb_k[k] = math.log(lb_fl / em1) / Delta
        valid_k = {}
        for dt in (1, 2, 3):
            lst = []
            for k in range(max(1, km1_dict[dt]), K + 1):
                if Sa_k[k] <= dt * K and Sb_k[k] >= -1.0:
                    sa, sb = min(max(0.0, Sa_k[k]), float(dt * K)), min(max(0.0, Sb_k[k]), float(dt * K))
                    ia, ib = min(int(math.floor(sa)), dt * K - 1), min(int(math.floor(sb)), dt * K - 1)
                    lst.append((k, ia, sa - ia, ib, sb - ib))
            valid_k[dt] = lst
        for it in range(34):
            all_subs = it >= 27
            nu = np.zeros((n, K + 1), dtype=np.float64)
            for (da, dt), (idxs, chs) in grp_arr.items():
                n_dead = dt - da
                U_chs = [U_int[chs[:, a]] for a in range(da)]
                km1_chs = [km1_arr[chs[:, a]] for a in range(da)]
                M_max = np.full((len(idxs), dt * K + 1), NEG_INF, dtype=np.int64)
                for bm in (range(1, 1 << da) if (all_subs or da <= 2) else [(1 << da) - 1]):
                    sel = [a for a in range(da) if (bm & (1 << a))]
                    if len(sel) == 1:
                        Ma = np.where(cols_K >= km1_chs[sel[0]][:, None], U_chs[sel[0]], NEG_INF)
                    else:
                        Ma = sup_merge_exact([U_chs[a] for a in sel], [km1_chs[a] for a in sel], K)[0]
                    Mt = conv_dead_exact(Ma, len(sel), n_dead, K)
                    M_max[:, : Mt.shape[1]] = np.maximum(M_max[:, : Mt.shape[1]], Mt)
                pk_val = np.max(M_max, axis=1).astype(np.float64)
                pk_pos = np.argmax(M_max, axis=1)
                for k, ia, fa, ib, fb in valid_k[dt]:
                    vm = np.maximum(
                        (1.0 - fa) * M_max[:, ia] + fa * M_max[:, ia + 1],
                        (1.0 - fb) * M_max[:, ib] + fb * M_max[:, ib + 1],
                    )
                    vm = np.where((pk_pos >= ia) & (pk_pos <= ib + 1), np.maximum(vm, pk_val), vm)
                    nu[idxs, k] = np.where(vm > -(1 << 48), ps[k] * vm, 0.0)
            rho_w = float(np.max(nu)) / float(np.max(U_int))
            U_blend = 0.25 * U_int.astype(np.float64) + 0.75 * (nu / max(rho_w, 1e-9))
            U_int = np.maximum(100, np.ceil(U_blend * (U_SCALE / float(np.max(U_blend)))).astype(np.int64))
            U_int[:, 0] = 0
            if it % 8 == 7:
                for dt in (1, 2, 3):
                    rows = np.where(q_dt == dt)[0]
                    if len(rows):
                        sub = U_int[rows]
                        exact_concave_hull_int(sub, km1_dict[dt])
                        U_int[rows] = sub
            for dt in (1, 2, 3):
                if km1_dict[dt] > 1:
                    U_int[q_dt == dt, 1 : km1_dict[dt]] = 0
    else:
        pos = np.clip(ys / Delta_prev, 0.0, float(K_prev))
        i0 = np.minimum(np.floor(pos).astype(np.int32), K_prev - 1)
        fr = pos - i0
        U_new = (1.0 - fr)[None, :] * u_prev[:, i0] + fr[None, :] * u_prev[:, i0 + 1]
        U_int = np.maximum(100, np.ceil(U_new * (U_SCALE / float(np.max(U_new)))).astype(np.int64))
        U_int[:, 0] = 0
        for dt in (1, 2, 3):
            rows = np.where(q_dt == dt)[0]
            if len(rows):
                sub = U_int[rows]
                exact_concave_hull_int(sub, km1_dict[dt])
                U_int[rows] = sub
            if km1_dict[dt] > 1:
                U_int[q_dt == dt, 1 : km1_dict[dt]] = 0

    for pit in range(max_pit):
        NU_req = np.zeros((n, K + 1), dtype=np.float64)
        max_r_box = 0.0
        for (da, dt), (idxs, chs) in grp_arr.items():
            n_dead = dt - da
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            km1_chs = [km1_arr[chs[:, a]] for a in range(da)]
            kmR_chs = [kmR_arr[chs[:, a]] for a in range(da)]
            U_grp = U_int[idxs].astype(np.float64)
            L_grp = L_lo[idxs]
            Uhi_grp = U_hi[idxs]
            km_grp = kmR_arr[idxs]
            kx_grp = kxR_arr[idxs]
            nu_grp = np.zeros((len(idxs), K + 1), dtype=np.float64)
            exc_grp = np.zeros((len(idxs), K), dtype=np.float64)
            km = km1_dict[dt]

            for bm in range((1 << da) - 1, 0, -1):
                sel = [a for a in range(da) if (bm & (1 << a))]
                if len(sel) == 1:
                    Ma_sm = np.where(cols_K >= km1_chs[sel[0]][:, None], U_chs[sel[0]], NEG_INF)
                    smin_sm = km1_chs[sel[0]]
                    smin_bx = kmR_chs[sel[0]]
                else:
                    Ma_sm, smin_sm = sup_merge_exact([U_chs[a] for a in sel], [km1_chs[a] for a in sel], K)
                    smin_bx = np.minimum.reduce([kmR_chs[a] + (smin_sm - km1_chs[a]) for a in sel])
                Mt = conv_dead_exact(Ma_sm, len(sel), n_dead, K)
                s_max_lim = (len(sel) + n_dead) * K
                p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)

                for k_knot in range(km, K):
                    if k_knot not in sub_by_k:
                        continue
                    k_reqs = []
                    for c in sub_by_k[k_knot]:
                        if c["SaR_lo"] > s_max_lim * B_C:
                            continue
                        active = c["SbL_hi"] >= smin_sm * B_C
                        if not np.any(active):
                            continue
                        act_pos = np.where(active)[0]
                        r_sub, m_sub = c["r"], c["m_sub"]
                        uL_k, uR_k = U_grp[act_pos, k_knot], U_grp[act_pos, k_knot + 1]
                        u0f = (uL_k * (m_sub - r_sub) + uR_k * r_sub) / m_sub
                        duf = (uR_k - uL_k) / m_sub
                        M0_B, dM_B = pick_tangent_exact(Mt, act_pos, smin_sm[act_pos], s_max_lim, p_pk_all[act_pos], c)
                        M0f, dMf = M0_B.astype(np.float64) / B_C, dM_B.astype(np.float64) / B_C
                        p0f, p1f = c["p0_hi"] / B_C, c["p1_hi"] / B_C
                        v0 = p0f * M0f
                        v1 = (p0f + p1f) * (M0f + dMf)
                        vm = (p0f + 0.5 * p1f) * (M0f + 0.5 * dMf)
                        in_box = (
                            (k_knot >= km_grp[act_pos])
                            & (k_knot < kx_grp[act_pos])
                            & (c["yR_hi"] >= L_grp[act_pos])
                            & (c["yL_lo"] <= Uhi_grp[act_pos])
                            & (c["SbL_hi"] >= smin_bx[act_pos] * B_C)
                        )
                        if np.any(in_box):
                            mr = float(
                                np.max(
                                    np.maximum(
                                        np.maximum(v0[in_box] / u0f[in_box], v1[in_box] / (u0f[in_box] + duf[in_box])),
                                        vm[in_box] / (u0f[in_box] + 0.5 * duf[in_box]),
                                    )
                                )
                            )
                            if mr > max_r_box:
                                max_r_box = mr
                        if r_sub == 0:
                            nu_grp[act_pos, k_knot] = np.maximum(nu_grp[act_pos, k_knot], v0)
                        else:
                            k_reqs.append((r_sub / m_sub, act_pos, v0))
                        if r_sub == m_sub - 1:
                            nu_grp[act_pos, k_knot + 1] = np.maximum(nu_grp[act_pos, k_knot + 1], v1)
                        else:
                            k_reqs.append(((r_sub + 1.0) / m_sub, act_pos, v1))
                        k_reqs.append(((r_sub + 0.5) / m_sub, act_pos, vm))
                    if k_reqs:
                        nuL, nuR = nu_grp[:, k_knot], nu_grp[:, k_knot + 1]
                        for s_fr, act_pos, v_req in k_reqs:
                            exc_grp[act_pos, k_knot] = np.maximum(
                                exc_grp[act_pos, k_knot], v_req - ((1.0 - s_fr) * nuL[act_pos] + s_fr * nuR[act_pos])
                            )
            sub_nu = nu_grp[:, km:]
            L_nu = sub_nu.shape[1]
            for w in (16, 8, 4, 2, 1):
                if 2 * w < L_nu:
                    np.maximum(sub_nu[:, w:-w], 0.5 * (sub_nu[:, :-2 * w] + sub_nu[:, 2 * w :]), out=sub_nu[:, w:-w])
            lift = np.zeros((len(idxs), K + 1), dtype=np.float64)
            lift[:, :-1] = exc_grp
            lift[:, 1:] = np.maximum(lift[:, 1:], exc_grp)
            nu_grp += lift
            NU_req[idxs] = nu_grp

        if max_r_box < 0.999982:
            nf = verify_regime_b_box_exact(
                U_int, q_dt, grp_arr, km1_dict, km1_arr, L_lo, U_hi, kmR_arr, kxR_arr, sub_by_k, K
            )
            if nf == 0:
                print(
                    f"  [Regime B] CERTIFIED [{la_f}, {lb_f}] K={K} (n_sub={n_sub}): "
                    f"nf=0, max_r={max_r_box:.6f} (pit={pit}, {time.time()-t0:.2f}s)",
                    file=sys.stderr,
                    flush=True,
                )
                return U_int, K, Delta

        rho_est = float(np.max(NU_req)) / float(np.max(U_int))
        if pit < n_align:
            U_blend = 0.25 * U_int.astype(np.float64) + 0.75 * (NU_req / max(rho_est, 1e-9))
            U_int = np.maximum(100, np.ceil(U_blend * (U_SCALE / float(np.max(U_blend)))).astype(np.int64))
        else:
            U_int = np.maximum(U_int, np.ceil(NU_req / gamma).astype(np.int64))
            if int(np.max(U_int)) > (1 << 20):
                U_int = np.maximum(100, np.ceil(U_int * (U_SCALE / float(np.max(U_int)))).astype(np.int64))
        U_int[:, 0] = 0
        for dt in (1, 2, 3):
            rows = np.where(q_dt == dt)[0]
            if len(rows):
                sub = U_int[rows]
                exact_concave_hull_int(sub, km1_dict[dt])
                U_int[rows] = sub
            if km1_dict[dt] > 1:
                U_int[q_dt == dt, 1 : km1_dict[dt]] = 0

    raise RuntimeError(f"Failed to certify Regime B [{la_f}, {lb_f}] (final max_r={max_r_box:.6f})")


def certify_lower_bound():
    """Certify strong spatial mixing for every lambda' in (0, 2791/1000] = (0, 2.791]."""
    # Stage 1 (M = 14): cover all lambda' in (0, 69/25] = (0, 2.76].
    q14, dt14, grp14 = build_weitz_srl_quotient(14)
    lam0 = Fraction(27, 10)  # 2.700
    solve_and_certify_regime_a(q14, dt14, grp14, lam0, K=48)
    covered = lam0

    u14, k14, d14 = None, None, None
    for la_s, lb_s, K, gm in [
        ("27/10", "549/200", 48, 0.99960),  # [2.700, 2.745]
        ("549/200", "69/25", 48, 0.99975),  # [2.745, 2.760]
    ]:
        la_f, lb_f = Fraction(la_s), Fraction(lb_s)
        check(la_f == covered, "Contiguous lower-bound interval gap in Stage 1")
        u14, k14, d14 = solve_and_certify_regime_b_box(
            q14, dt14, grp14, la_f, lb_f, K=K, gamma=gm,
            u_prev=u14, K_prev=k14, Delta_prev=d14, n_align=5, max_pit=25,
        )
        covered = lb_f
    del q14, dt14, grp14, u14
    gc.collect()

    # Stage 2 (M = 16): cover all lambda' in [69/25, 2791/1000] = [2.760, 2.791].
    q16, dt16, grp16 = build_weitz_srl_quotient(16)
    u16, k16, d16 = None, None, None
    for la_s, lb_s, K, gm, na, mp_it in [
        ("69/25", "139/50", 64, 0.99975, 6, 24),         # [2.760, 2.780]
        ("139/50", "697/250", 96, 0.99990, 6, 26),       # [2.780, 2.788]
        ("697/250", "2791/1000", 128, 0.99995, 6, 28),   # [2.788, 2.791]
    ]:
        la_f, lb_f = Fraction(la_s), Fraction(lb_s)
        check(la_f == covered, "Contiguous lower-bound interval gap in Stage 2")
        u16, k16, d16 = solve_and_certify_regime_b_box(
            q16, dt16, grp16, la_f, lb_f, K=K, gamma=gm,
            u_prev=u16, K_prev=k16, Delta_prev=d16, n_align=na, max_pit=mp_it,
        )
        covered = lb_f
    del q16, dt16, grp16, u16
    gc.collect()

    target_lo = Fraction(2791, 1000)
    check(covered == target_lo, "Lower-bound chain did not reach 2791/1000")
    return covered


# ============================================================================
# Part 2: Upper Bound (lambda_u <= 2617/500 = 5.234)
# Geometry & supervector formulation builds upon Blanca-Chen-Galvin-Randall-
# Tetali (2019) and open-math-agents PRs #234942 / #242122 / #244010
# (Apache-2.0), adding the Hole-Filled No-Saddle Rule on (tilde{R}, C) and
# incremental 4-connectedness exclusion at window W = 34.
# ============================================================================


def build_peierls_contour_table(window, count_only=False):
    """Enumerate valid Peierls contour histories at window and build uint32 transition table."""
    t0 = time.time()
    check(3 <= window <= 60, "Contour window must lie in [3, 60]")
    gw = 256
    center = 128 * gw + 128
    s0, s1, s2, s3 = gw, 1, -gw, -1
    step = (s0, s1, s2, s3)
    n0, n1, n2, n3 = 2 * gw, 2, -2 * gw, -2
    n01, n03, n21, n23 = n0 + n1, n0 + n3, n2 + n1, n2 + n3
    # Same-parity ||z - z'||_1 = 2 offsets in doubled coordinates (8-neighbor K8 graph).
    k0, k1, k2, k3 = 4 * gw, -4 * gw, 4, -4
    k4, k5, k6, k7 = 2 * gw + 2, 2 * gw - 2, -2 * gw + 2, -2 * gw - 2
    k8 = (k0, k1, k2, k3, k4, k5, k6, k7)

    unk = 255
    labels = bytearray([unk]) * (gw * gw)
    visited = bytearray(gw * gw)
    seen_stamp = [0] * (gw * gw)
    stamp_counter = 0

    first = center + gw
    labels[center] = 0
    labels[center + n0] = 0
    visited[first] = 1
    trail = []
    trail_append = trail.append
    trail_pop = trail.pop

    words_w = array("q")
    words_w1 = array("q")
    check(words_w.itemsize == np.dtype(np.int64).itemsize, "Expected 64-bit signed integer array")
    w_append = words_w.append
    w1_append = words_w1.append

    def is_sealed_k8_component(root, st_id):
        """Return True iff the K8-component of label-1 vertex root has zero unknown K8-neighbors."""
        loc_labels = labels
        if (
            loc_labels[root + k0] == unk
            or loc_labels[root + k1] == unk
            or loc_labels[root + k2] == unk
            or loc_labels[root + k3] == unk
            or loc_labels[root + k4] == unk
            or loc_labels[root + k5] == unk
            or loc_labels[root + k6] == unk
            or loc_labels[root + k7] == unk
        ):
            return False
        loc_seen = seen_stamp
        loc_seen[root] = st_id
        comp_q = [root]
        qpop = comp_q.pop
        qapp = comp_q.append
        has_open = False
        while comp_q:
            u = qpop()
            for ko in k8:
                nb = u + ko
                lnb = loc_labels[nb]
                if lnb == unk:
                    has_open = True
                elif lnb == 1 and loc_seen[nb] != st_id:
                    loc_seen[nb] = st_id
                    qapp(nb)
        return not has_open

    def propagate_and_check(stack, mk_start, depth):
        nonlocal stamp_counter
        spop = stack.pop
        sapp = stack.append
        loc_labels = labels
        while stack:
            packed = spop()
            v = packed >> 1
            lab = packed & 1
            cur = loc_labels[v]
            if cur != unk:
                if cur != lab:
                    return False
                continue
            loc_labels[v] = lab
            trail_append(v)
            if lab == 1:
                # Rule A: every label-1 site has four label-0 primal neighbors.
                sapp((v + n0) << 1)
                sapp((v + n1) << 1)
                sapp((v + n2) << 1)
                sapp((v + n3) << 1)
            else:
                # Rule B: every label-0 site has at least one label-1 primal neighbor.
                for u in (v, v + n0, v + n1, v + n2, v + n3):
                    if loc_labels[u] != 0:
                        continue
                    l0 = loc_labels[u + n0]
                    if l0 == 1:
                        continue
                    l1 = loc_labels[u + n1]
                    if l1 == 1:
                        continue
                    l2 = loc_labels[u + n2]
                    if l2 == 1:
                        continue
                    l3 = loc_labels[u + n3]
                    if l3 == 1:
                        continue
                    n_unk = 0
                    sole = 0
                    if l0 == unk:
                        n_unk = 1
                        sole = u + n0
                    if l1 == unk:
                        n_unk += 1
                        sole = u + n1
                    if n_unk < 2 and l2 == unk:
                        n_unk += 1
                        sole = u + n2
                    if n_unk < 2 and l3 == unk:
                        n_unk += 1
                        sole = u + n3
                    if n_unk == 0:
                        return False
                    if n_unk == 1:
                        sapp((sole << 1) | 1)

                # Rule C (Hole-Filled No-Saddle Rule): since tilde{R} = Z^2 \ C and C are both
                # 4-connected in Z^2, no 1x1 primal square can have all four corners label 0.
                la, lb, ld = loc_labels[v + n0], loc_labels[v + n1], loc_labels[v + n01]
                if la != 1 and lb != 1 and ld != 1:
                    zc = (la == 0) + (lb == 0) + (ld == 0)
                    if zc == 3:
                        return False
                    if zc == 2:
                        sapp(((v + (n0 if la == unk else (n1 if lb == unk else n01))) << 1) | 1)

                la, lb, ld = loc_labels[v + n0], loc_labels[v + n3], loc_labels[v + n03]
                if la != 1 and lb != 1 and ld != 1:
                    zc = (la == 0) + (lb == 0) + (ld == 0)
                    if zc == 3:
                        return False
                    if zc == 2:
                        sapp(((v + (n0 if la == unk else (n3 if lb == unk else n03))) << 1) | 1)

                la, lb, ld = loc_labels[v + n2], loc_labels[v + n1], loc_labels[v + n21]
                if la != 1 and lb != 1 and ld != 1:
                    zc = (la == 0) + (lb == 0) + (ld == 0)
                    if zc == 3:
                        return False
                    if zc == 2:
                        sapp(((v + (n2 if la == unk else (n1 if lb == unk else n21))) << 1) | 1)

                la, lb, ld = loc_labels[v + n2], loc_labels[v + n3], loc_labels[v + n23]
                if la != 1 and lb != 1 and ld != 1:
                    zc = (la == 0) + (lb == 0) + (ld == 0)
                    if zc == 3:
                        return False
                    if zc == 2:
                        sapp(((v + (n2 if la == unk else (n3 if lb == unk else n23))) << 1) | 1)

        # Rule D (4-Connectedness of tilde{R} and C): incrementally test any label-1 center
        # touched by newly assigned sites trail[mk_start:] for a sealed finite K8-component.
        if depth >= 5:
            stamp_counter += 1
            st_id = stamp_counter
            loc_seen = seen_stamp
            for idx_t in range(mk_start, len(trail)):
                vt = trail[idx_t]
                if loc_labels[vt] == 1:
                    if loc_seen[vt] != st_id and is_sealed_k8_component(vt, st_id):
                        return False
                else:
                    for ko in k8:
                        nb1 = vt + ko
                        if loc_labels[nb1] == 1 and loc_seen[nb1] != st_id:
                            if is_sealed_k8_component(nb1, st_id):
                                return False
        return True

    def dfs(mid, d_idx, word, depth):
        left = (d_idx + 1) & 3
        d = step[d_idx]
        t = step[left]
        corner = mid + d + 2 * t
        other = mid - d + 2 * t
        suf2 = word & 3

        if depth == window:
            w_append(word)
            if count_only:
                return
            nd_leaf = depth + 1
            if suf2 != 0:
                nxt0 = mid + t - d
                if not visited[nxt0]:
                    mk = len(trail)
                    if propagate_and_check([((corner << 1) | 1), (other << 1)], mk, nd_leaf):
                        w1_append(word << 1)
                    while len(trail) > mk:
                        labels[trail_pop()] = unk
            if suf2 != 3:
                nxt1 = mid + t + d
                if not visited[nxt1]:
                    mk = len(trail)
                    if propagate_and_check([(corner << 1), ((other << 1) | 1)], mk, nd_leaf):
                        w1_append((word << 1) | 1)
                    while len(trail) > mk:
                        labels[trail_pop()] = unk
            return

        nd = depth + 1
        # bit = 0: corner is even-in-C (label 1), other is odd-in-C (label 0).
        if not (depth >= 2 and suf2 == 0):
            nxt0 = mid + t - d
            if not visited[nxt0]:
                mk = len(trail)
                if propagate_and_check([((corner << 1) | 1), (other << 1)], mk, nd):
                    visited[nxt0] = 1
                    dfs(nxt0, left, word << 1, nd)
                    visited[nxt0] = 0
                while len(trail) > mk:
                    labels[trail_pop()] = unk

        # bit = 1: corner is even-in-tilde{R} (label 0), other is forced to odd-in-tilde{R} (label 1).
        if not (depth >= 2 and suf2 == 3):
            nxt1 = mid + t + d
            if not visited[nxt1]:
                mk = len(trail)
                if propagate_and_check([(corner << 1), ((other << 1) | 1)], mk, nd):
                    visited[nxt1] = 1
                    dfs(nxt1, (left + 2) & 3, (word << 1) | 1, nd)
                    visited[nxt1] = 0
                while len(trail) > mk:
                    labels[trail_pop()] = unk

    dfs(first, 0, 0, 0)
    if count_only:
        return len(words_w)

    states = np.frombuffer(words_w, dtype=np.int64)
    exts = np.frombuffer(words_w1, dtype=np.int64)
    count = len(states)
    n_ext = len(exts)
    check(0 < count < np.iinfo(np.uint32).max, "State count exceeds uint32 table capacity")
    check(bool(np.all(states[1:] > states[:-1])), "Enumerated contour words not strictly sorted")
    print(
        f"[Upper W={window}] states={count:,}, transitions={n_ext:,} enumerated in {time.time()-t0:.2f}s",
        file=sys.stderr,
        flush=True,
    )

    t1 = time.time()
    edges = np.zeros((count + 1, 2), dtype=np.uint32)
    mask_w = (1 << window) - 1
    chunk = 2_000_000
    for s_i in range(0, n_ext, chunk):
        ex_c = exts[s_i : s_i + chunk]
        pref = ex_c >> 1
        src = np.searchsorted(states, pref)
        check(bool(np.all((src < count) & (states[np.minimum(src, count - 1)] == pref))), "Missing prefix in history table")
        del pref
        suf = ex_c & mask_w
        dst = np.searchsorted(states, suf)
        check(bool(np.all((dst < count) & (states[np.minimum(dst, count - 1)] == suf))), "Missing suffix in history table")
        del suf
        edges[src + 1, ex_c & 1] = dst + 1
    del words_w, words_w1, states, exts
    gc.collect()
    print(f"  [Upper W={window}] transition table verified in {time.time()-t1:.2f}s", file=sys.stderr, flush=True)
    return edges


def certify_peierls_growth(edges, rate, tilt, warm_iters=140, max_exact_steps=25):
    """Propose positive int64 supervector v and strictly verify A v <= rate * v on every row."""
    t0 = time.time()
    p, q = tilt.numerator, tilt.denominator
    check(p > 0 and q > 0 and rate > 1, "Invalid Peierls rate or tilt")
    common = p * q
    threshold = rate.numerator * common
    mult = rate.denominator
    largest_factor = mult * max(p * p, q * q, common)
    max_i64 = (1 << 63) - 1
    limit = min(1 << 40, (max_i64 - threshold) // (threshold + 2 * largest_factor))
    check(limit >= 1024, "Rational rate/tilt exhausts signed int64 overflow budget")

    e0 = edges[:, 0]
    e1 = edges[:, 1]
    check(int(e0.max()) < len(edges) and int(e1.max()) < len(edges), "Transition index out of range")

    # Float64 damped Perron iteration ONLY to propose initial integer weights.
    w0_f = float(p) / float(q)
    w1_f = float(q) / float(p)
    x = np.ones(len(edges), dtype=np.float64)
    x[0] = 0.0
    for _ in range(warm_iters):
        nx = (x[e0] + x[e1]) if tilt == 1 else (w0_f * x[e0] + w1_f * x[e1])
        nx[0] = 0.0
        rmax = float(np.max(nx[1:] / x[1:]))
        x = 0.2 * x + 0.8 * (nx / rmax)

    target_scale = min(1 << 30, limit // 4)
    weights = np.ceil(x * (target_scale / float(np.max(x[1:])))).astype(np.int64)
    del x, nx
    np.maximum(weights, 1, out=weights)
    weights[0] = 0

    f0 = p * p * mult
    f1 = q * q * mult
    for step_i in range(max_exact_steps):
        check(
            int(weights[0]) == 0 and bool(np.all(weights[1:] > 0)) and int(np.max(weights)) < limit,
            "Candidate integer supervector violated positivity or int64 overflow bound",
        )
        if tilt == 1:
            scaled = (weights[e0] + weights[e1]) * mult
        else:
            scaled = weights[e0] * f0 + weights[e1] * f1
        if np.all(scaled <= threshold * weights):
            print(
                f"  [Upper] CERTIFIED exact int64 A v <= ({rate}) v in {step_i} steps ({time.time()-t0:.2f}s)",
                file=sys.stderr,
                flush=True,
            )
            return step_i
        weights = (scaled + threshold - 1) // threshold
        np.maximum(weights, 1, out=weights)
        weights[0] = 0
        if np.any(weights >= limit):
            break
    raise RuntimeError("Exact int64 Peierls contour growth verification failed")


def certify_peierls_tail(window, count, rate, tilt, upper):
    """Certify the full Peierls contour incoming flow < 1/3 in exact Fraction arithmetic."""
    ratio = (rate ** 4) / (1 + upper)
    check(0 < ratio < 1, "Peierls series ratio is not strictly below 1")
    gap = 1 - ratio
    block = (gap.denominator + gap.numerator - 1) // gap.numerator
    # Bernoulli's inequality: (1/ratio)^block = (1 + gap/ratio)^block >= 1 + block*gap >= 2,
    # so ratio^(b * block) <= 2^(-b). Up to (8*ell + 1)^2 <= 81*ell^2 start midpoints and <= 4 preimages.
    check((1 + block * (1 / ratio - 1)) >= 2, "Bernoulli block base check failed")
    coeff = Fraction(4 * 81 * count) / (tilt ** 4)
    for b in range(1, 512):
        first = b * block
        if 4 * first <= window + 1:
            continue
        poly = (first ** 2) / gap + 2 * first * ratio / (gap ** 2) + ratio * (1 + ratio) / (gap ** 3)
        if coeff * poly < Fraction(1 << b, 3):
            print(
                f"  [Upper] CERTIFIED Peierls series < 1/3 for ell >= {first:,} at lambda >= {upper}",
                file=sys.stderr,
                flush=True,
            )
            return first
    raise RuntimeError("Could not certify Peierls tail below 1/3")


def certify_upper_bound():
    """Certify phase coexistence for all lambda >= 2617/500 = 5.234."""
    c18 = build_peierls_contour_table(18, count_only=True)
    check(c18 == 7_202, f"Unexpected W=18 contour state count {c18}")

    window = 34
    expected_states = 11_099_676
    tilt = Fraction(1, 1)
    rate = Fraction(15801, 10000)   # 1.5801; (1.5801)^4 - 1 = 5.233590845601 < 5.234
    upper = Fraction(2617, 500)     # 5.234

    edges = build_peierls_contour_table(window, count_only=False)
    count = len(edges) - 1
    check(count == expected_states, f"Unexpected W={window} contour state count {count}")
    certify_peierls_growth(edges, rate, tilt)
    del edges
    gc.collect()
    certify_peierls_tail(window, count, rate, tilt, upper)
    return upper


def main():
    t_start = time.time()
    lo_cert = certify_lower_bound()
    hi_cert = certify_upper_bound()
    check(lo_cert == Fraction("2.791") and hi_cert == Fraction("5.234"), "Endpoint mismatch")
    print(
        f"[DONE] Certified lambda_u(Z^2) in [2.791, 5.234] = [{lo_cert}, {hi_cert}] in {time.time()-t_start:.2f}s",
        file=sys.stderr,
        flush=True,
    )
    print(json.dumps({"interval": ["2.791", "5.234"]}))


if __name__ == "__main__":
    main()
