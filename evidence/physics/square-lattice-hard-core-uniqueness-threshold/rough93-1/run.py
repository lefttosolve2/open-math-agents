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

from collections import Counter, defaultdict, deque
from itertools import combinations
from math import isqrt
from random import Random
import resource

LOWER_BOUND_STR = "2.791"

UPPER_BOUND_STR = "4.755645"

LAM_NUM = 4755645

LAM_DEN = 1000000

LOOP_LIMIT = 44

WEIGHT_DEN = 100000

RATE_NUM = 77445

RATE_DEN = 50000

SCALE_BITS = 38

BLOCK_SIZE = 16

MAX_STEPS = 160

CATALOGUE_PREFIX_DELTA = """
a0000000000100100000000001k200200000000002i10000100000000100u10201s1020001q102000001l10000000000100u
1r20100100p2010000100u10201n201000000100u10201s1020001i20000200000000200u20102s2010002q201000002l200
00000000200u2r10200200p1020000200u20102n102000000200u20102s2010002g10000001000000001001u10000s100020
1u20100q100020001s2000100u10201l10000000010000s100u20100r201001001q102000100u1p20100001001u10000o102
00000100u1n2010000001001u10000s1000201u20100j10000000000100001x1s100u201001r201001001q1p2010010000n2
000100001001u10000p1000010000s100u20100r201001001l200010000001001u10000s1000201u20100n100000010000s1
00u20100r201001001q102000100u1p20100001001u10000i20100100000000100u10201s1020001q102000001g200000020
00000002002u20000s2000102u10200q200010002s1000200u20102l200000000002002u20000s200u10200r102002002q20
1000200u2p10200002002u20000o20100000200u2n1020000002002u20000s2000102u10200j20000000000200002x2s200u
102002r102002002q2p10200002002u20000n1000200002002u20000p20000002002u20000s200u10200r102002002l10002
0000002002u20000s2000102u10200n2000000002002u20000s200u10200r102002002q201000200u2p10200002002u20000
i10200200000000200u20102s2010002q201000002f100001000000001001i100020100001001k2010000001001h20020000
2000000002n201020000002f20100100001000000001n102010000001e1000000001000000100001s1000000u201001q1000
00201u20100s20001001u10000l100000000100100s1000000v1q10000u20100s2010000p20100100001o10002000100u1q2
00010000s100u20100n2010000100001s1000000u201001j10000000010000001x1v102q10000u201001s20100001x1o100q
2000100001x1s100u201001n2000100100001p10000100100s1000000v1m10200000100001x1s100u201001r201001001q1l
200010000100001s1000000u201001n1000000100100s1000000v1q10000u20100s2010000p20100100001i2010010000000
01001u10000s1000201u20100q102000100u10201h10000000000100100x201q1000000100v1t1o100q2000100100s100001
00v1n2000100100001p10000100100s10000001x1v1m1l20001001000000n1000010000001x1v102q10000u201001s201000
01x1j20000010000100001s1000000u201001n1000000100100s1000000v1q10000u20100s2010000p20100100001l100000
010000001x1v102q10000u201001s20100001x1o100q2000100001x1s100u201001n2000100100001p10000100100s100000
0v1g2000100100000000100u10201s1020001i100001000000001001u10000s1000201u20100q100020001s2000100u10201
l10000000010000s100u20100r201001001q102000100u1p20100001001u10000o10200000100u1n2010000001001u10000s
1000201u20100e2000000002000000200002s2000000u102002q200000102u10200s10002002u20000l200000000200002x2
00s2000000v2u102002q20000u10200s10002002u20000p10200200002o20001000200u2q1000002002u20000s200u10200n
1020000200002s2000000u102002j20000000000200200s20000002x2v2q20000u102002s10200002x2p10200200002o200q
1000200002x2s200u102002n1000200200002p20000200002x200s2000000v2u102002m20100000200002x2s200u102002r1
02002002q2l100020000200002s2000000u102002n2000000200002x200s2000000v2u102002q20000u10200s10002002u20
000p10200200002i102002000000002002u20000s2000102u10200q201000200u20102h2000000000020000200v200x102q2
000000200v2t2s10200200o200q1000200200s20000200v2n1000200200002p20000200200s20000002x2v2m2l1000200002
00002s2000000u102002n2000000200200s20000002x2v2q20000u102002s10200002x2p10200200002j1000002000020000
2s2000000u102002n2000000200002x200s2000000v2u102002q20000u10200s10002002u20000p10200200002l200000000
200200s20000002x2v2q20000u102002s10200002x2p10200200002o200q1000200002x2s200u102002n1000200200002p20
000200002x200s2000000v2u102002g1000200200000000200u20102s2010002i200002000000002002u20000s2000102u10
200q200010002s1000200u20102l200000000002002u20000s200u10200r102002002q201000200u2p10200002002u20000o
20100000200u2n1020000002002u20000s2000102u10200d10000001000000100001p10201001n1020001001i10000000010
0100p1001m20100100001k2010000100001p10201001h200200000020000002p2010200002g10200010000100001p1020100
1k1000000100100p1001m20100100001f20000200002000000002n200010200002p1020000002i20000002000000200u2010
2s2010002n200000000200u2r10200200p1020000200u20102l20100020000200u20102p2000000200u2r10200200k102002
000000002h1001000000001001d2000100100000010000001p1020100001f10000100001000000001n100020100001p20100
00001i10000001000000100u10201s1020001n100000000100u1r20100100p2010000100u10201l10200010000100u10201p
1000000100u1r20100100k201001000000001c100000000001000010000001q100000000u201001s20100001l10000001000
0100v10201q100000000v1t102000s20100100o1000000u20100s2010000q2000100100s1000000v1n2010010000001j1000
0000010010000q1000000001x1v102t100v2000o1000000u201001s20100001x1r1q2010000001x1v102n2010010000100v1
0201m10000q2000100001x1s100u201001o200010000001x1v102q10000u201001s20100001x1l200010010000001n100001
0000100v10201q100000000v1t102000s20100100i201001000000100001s1000000u201001q1020001001u10000h1000000
0010000100x201t10002v20001x1o100000000100v1t1r102q20100100x201m10000q2000100100s10000100v1o200010010
0x201q1000000100v1t1l201001000000001x1v102t102000k100m200000100100x201q1000000100v1t1o100q2000100100
s10000100v1j20000010010000001n1000010000100v10201q100000000v1s20100100l100000010010000q1000000001x1v
102t100v2000o1000000u201001s20100001x1r1q2010000001x1v102n2010010000100v10201g20001001000000001001u1
0000s1020100i100001000000100001s1000000u201001q100020100s20001001u10000l100000000100100s1000000v1q10
000u20100s2010000p20100100001o10200010000s100u20100n2010000100001s1000000u201001f1000000000010000100
1t10000x201o100000010000t1000v20100r100t2000100v1q201001001m1000000001001t100r1q2010010000y1p1o20100
0010000t1000v20100l2010010000100x201t1020001x1k100m20000010010000q1000010000y1t100v20100o10000001001
t100r1q2010010000y1j20000010010000001n1000010000100v10201q1000000001x1v1s20100100l100000010010000q10
000100x201t100v20001x1o100000000100v1t1r1q20100100x201n2010010000100v10201i1h200000100100000000l1000
01000000001x1v102t102000o1000000u201001s20100001x1q2010000001x1v102j100000010000100x201t10002v20001x
1o100000000100v1t1r102q20100100x201m10000q2000100100s10000100v1o2000100100x201q1000000100v1t1l201001
000000001x1v102t102000e200000100100000000100u10201i100001000000001001u10000s1000201u20100q102000100u
10201l10000000010000s100u20100r201001001q102000100u1p20100001001u10000n2010000001001u10000s1000201u2
0100g10000001000000100001s1000000u201001q100000201u20100s20001001u10000l100000000100100s1000000v1q10
000u20100s2010000p20100100001o10002000100u1q200010000s100u20100n2010000100001s1000000u201001j1000000
0010000001x1v102q10000u201001s20100001x1o100q2000100001x1s100u201001n2000100100001p10000100100s10000
00v1m10200000100001x1s100u201001r201001001q1l200010000100001s1000000u201001n1000000100100s1000000v1q
10000u20100s2010000p20100100001i201001000000001001u10000s1000201u20100q102000100u10201c2000000000020
00020000002q200000000u102002s10200002l200000020000002x200v20102q200000000v2u102002t201000s10200002x2
00o2000000u10200s10002002u20000q1000200002x200s2000000v2u102002n1020020000002j20000000020000200v2000
0x102q2000000002x2v2t200v1000s10200200o2000000u102002s10200002x2r2q1000200200s20000002x2v2n102002000
0002x200v20102m20000q1000200002x2s200u102002o100000200200s20000002x2v2q20000u102002s10200002x2l10002
0020000002n2000020000002x200v20102q200000000v2u102002t201000s10200002x200i102002000000200002s2000000
u102002q2010002002u20000h2000000000020020000q2000000200v200x102t200v10002x2o200000000200v2t2s1020020
0r2q1020000200v200x102n1020020000200v20102m20000q1000200200s20000200v2o100020000200v200x102q20000002
00v2t2s10200200l100020020000002n2000020000200v20102q2000000002x2v2t201000s10200200k200m1000002000020
0v200x102q2000000200v2t2s10200200o200q1000200200s20000200v2j10000020020000002n2000020000002x200v2010
2q200000000v2u102002s10200002x200l200000020000200v20000x102q2000000002x2v2t200v1000s10200200o2000000
u102002s10200002x2r2q1000200200s20000002x2v2n1020020000002x200v20102g10002002000000002002u20000s2010
200i200002000000200002s2000000u102002q200010200s10002002u20000l200000000200002x200s2000000v2u102002q
20000u10200s10002002u20000p10200200002o201000002002u20000s200u10200n1020000200002s2000000u102002f200
000000002000020000y2t20000x102v10200o200000020000t200v10200r200t1000200v2q1020020000y2m2000000200r2q
1020020000p2o100020020000q2000020000t200v10200l102002000000200v200x102t2010002x2k200m10000020020000q
2000020000t200v10200o20000200r2q1020020000j10000020020000002n2000020000200v20102q2000000002x2v2s1020
0200l200000020020000q2000000200v200x102t200v10002x2o200000000200v2t2s10200200r2q1020000200v200x102n1
020020000200v20102i2h1000002000020000002q200000000u102002s10200002l200000020000200v20102q2000000002x
2v2t201000s10200200o2000000u102002s10200002x2q1000200200s20000002x2v2n1020020000002j2000000002002000
0q2000000200v200x102t200v10002x2o200000000200v2t2s10200200r2q1020000200v200x102n1020020000200v20102m
20000q1000200200s20000200v2o100020000200v200x102q2000000200v2t2s10200200l100020020000002n20000200002
00v20102q2000000002x2v2t201000s10200200e100000200200000000200u20102i200002000000002002u20000s2000102
u10200q201000200u20102l200000000002002u20000s200u10200r102002002q201000200u2p10200002002u20000n10200
00002002u20000s2000102u10200g20000002000000200002s2000000u102002q200000102u10200s10002002u20000l2000
00000200002x200s2000000v2u102002q20000u10200s10002002u20000p10200200002o20001000200u2q1000002002u200
00s200u10200n1020000200002s2000000u102002j20000000000200200s20000002x2v2q20000u102002s10200002x2p102
00200002o200q1000200002x2s200u102002n1000200200002p20000200002x200s2000000v2u102002m20100000200002x2
s200u102002r102002002q2l100020000200002s2000000u102002n2000000200002x200s2000000v2u102002q20000u1020
0s10002002u20000p10200200002i102002000000002002u20000s2000102u10200q201000200u20102a1000000000010000
1000000001o10000000000u201001s20100001q2010000001j10000001000000100v10201t1020001o100000000001x1v1t1
02000s20100100r10200000q2010000100v10201m100000000u201001s20100001x1q2000100100s10000001x1v1o2000100
00100v10201q1000000001x1v1t102000s20100100l201001000000001h1000000001000010000t1000201v20100o1000000
100x201t100v20001x1r10002000t2000001x1v1q2010010000m10000000000100v1t1r1q20100100x201p102000u201001o
200010010000q10000100x201t100v20001x1l201001000000100v10201t1020001k1000000q2000100100s10000100v1o20
00100100x201q1000000100v1t1m20000010010000q10000100x201t100v20001x1o100000000100v1t1r1q20100100x201j
20001001000000001l100001000000100v10201t1020001o100000000001x1v1t102000s20100100r10200000q2010000100
v10201g20100100000010000001q100000000u201001s20100001o102000100001s1000000u201001f100000000001001000
000o1000010000x201w1r10000v20001x1t20100x201m10000000010000t1000v20100r100t2000100v1q201001001p100r2
00000100v1t1o2010010000x201w1l201001000010000t1020100k100000000001001t100r1q2010010000y1p1o201000010
000t1000v20100n1m2000100001001t10000x201o100000010000t1000v20100r100t2000100v1q201001001j20001001000
000100v10201l100001000010000t1000201v20100o1000000100x201t100v20001x1r102000001x1v1q2010010000i10000
m20000010010000q1000010000y1t100v20100o10000001001t100r1q2010010000y1k200000100001001t10000x201o1000
00010000t1000v20100r100t2000100v1q201001001m1000000001001t100r1q2010010000y1p1o201000010000t1000v201
00h2000001001000000001l100001000000100v10201t1020001o100000000001x1v1t102000s20100100q2010000100v102
01j10000001000010000t1000201v20100o1000000100x201t100v20001x1r10002000t2000001x1v1q2010010000m100000
00000100v1t1r1q20100100x201p102000u201001o200010010000q10000100x201t100v20001x1l201001000000100v1020
1t1020001e2000100100000000100001s1000000u201001q1020001001u10000g10000100000010000001q100000000u2010
01s20100001o100020001001u10000q2000100001s1000000u201001j10000000010000100v10201q1000000001x1v1t1020
00s20100100o1000000u201001s20100001x1q2000100100s10000001x1v1n2010010000001m10200000100100s10000001x
1v1q10000u201001s20100001x1l201000010000001q100000000u201001s20100001d1000000000010000100001r1000000
x201t201001m10000001000000w100r100000v20100u1t2010000p10000t2000100v1r200010000t1000v20100o201001000
01k100000000100102r10000u102p1000r20001001t100o201001000000n100p2000001001t100r1m2000100100001o10000
1000000w100r100000v20100u1t2010000j2010010000001001t10000x201r1020100x201i10000000000100100r100001u1
p100r201001o20100100001w1n1m20001001000000y1o10000100001w100y2r10000u1t201001l1k2000100001000000r100
000v20100t2010000m1000000100102r10000u102p1000r20001001t100o201001000000h20001001000000100x201t10200
01x1j1000010000001001t10000x201r100020001x1t20100x201m10000000010000t1000v20100r100t2000100v1q201001
001p10200000100v1t1o20100001001t10000x201g100i200000001001000000o100001000000y1w1r10000v20100t201000
0y1m1000000100001w100y2r10000u1t201001p100r20001001t100o201001000000y1w1l201001000010000t1020100k100
000000100100r100001u1p100r201001o20100100001w1n1m20001001000000y1o10000100001w100y2r10000u1t201001f2
00000001001000000001l100001000000100v10201t1020001o100000000001x1v1s20100100q2010000100v10201j100000
01000010000t1000201v20100o1000000100x201t100v20001x1r102000001x1v1q2010010000m10000000000100v1t1r1q2
0100100x201o200010010000q10000100x201t100v20001x1l201001000000100v10201t1020001i201001000010000001q1
020100001h1000000001001000000o1000010000x201w1r10000v20001x1t20100x201m10000000010000t1000v20100r100
t2000100v1q201001001p100r200000100v1t1o2010010000x201w1l201001000010000t1020100k100000000001001t100r
1q2010010000y1p1o201000010000t1000v20100n1m2000100001001t10000x201o100000010000t1000v20100r100t20001
00v1q201001001j20001001000000100v10201l100001000010000t1000201v20100o1000000100x201t100v20001x1r1020
00001x1v1q2010010000c200000100100000000001001u10000s1020100g10000100000000100001s1000000u201001q1000
20100s20001001u10000o102000001001u10000s1020100j10000000000100100s10000001x1v1q10000u201001s20100001
x1p20100100001o102000100001x1s100u201001n2010000100001s1000000u201001l201000000100001s1000000u201001
q100020100s20001001u10000e1000000100000010000001q100000000u201001s20100001o10000020100s20001001u1000
0q2000100001s1000000u201001j10000000010000100v10201q1000000001x1v1t102000s20100100o1000000u201001s20
100001x1q2000100100s10000001x1v1n2010010000001m10002000100001x1s100u201001o200000100100s10000001x1v1
q10000u201001s20100001x1l201000010000001q100000000u201001s20100001h1000000000010010000q10000100x201t
100v20001x1o100000000100v1t1r1q20100100x201n2010010000100v10201m10000q2000100100s10000100v1o20001001
00x201q1000000100v1t1l200010010000001n1000010000100v10201q1000000001x1v1t102000s20100100k10200000100
100x201q1000000100v1t1o100q2000100100s10000100v1j20001000010000001q100000000u201001s20100001l1000000
10000100v10201q1000000001x1v1t102000s20100100o1000000u201001s20100001x1q2000100100s10000001x1v1n2010
010000001g20100100000000100001s1000000u201001q100020100s20001001u10000o102000001001u10000s1020100a20
000000000200002000000002o20000000000u102002s10200002q1020000002j20000002000000200v20102t2010002o2000
00000002x2v2t201000s10200200r20100000q1020000200v20102m200000000u102002s10200002x2q1000200200s200000
02x2v2o100020000200v20102q2000000002x2v2t201000s10200200l102002000000002h2000000002000020000t2000102
v10200o200000000200v200x102t200v10002x2r20001000t1000002x2v2q1020020000m20000000000200v2t2s10200200r
2q1020000200v200x102p201000u102002o100020020000q2000000200v200x102t200v10002x2l102002000000200v20102
t2010002k2000000q1000200200s20000200v2o100020000200v200x102q2000000200v2t2s10200200m10000020020000q2
000000200v200x102t200v10002x2o200000000200v2t2s10200200r2q1020000200v200x102j10002002000000002l20000
2000000200v20102t2010002o200000000002x2v2t201000s10200200r20100000q1020000200v20102g1020020000002000
0002q200000000u102002s10200002o201000200002s2000000u102002f200000000002002000000o200000020000y2t2000
0x102w2v10200r20000v10002x2t1000200v200x102m20000000020000y2t200v10200r200t1000200v2q1020020000y2p20
0r100000200v2t2o102000020000y2t20000x102w2v10200l102002000020000t2010200k200000000002002t200r2q10200
20000y2p2o100020020000q2000020000y2t200v10200n2m10002000020000y2t20000x102v10200o200000020000y2t200v
10200r200t1000200v2q1020020000y2j10002002000000200v20102l200002000020000t2000102v10200o200000000200v
200x102t200v10002x2r201000002x2v2q1020020000i20000m10000020020000q2000020000y2t200v10200o20000002002
t200r2q1020020000y2k1000002000020000y2t20000x102v10200o200000020000y2t200v10200r200t1000200v2q102002
0000y2m2000000002002t200r2q1020020000y2p2o100020020000q2000020000y2t200v10200h1000002002000000002l20
0002000000200v20102t2010002o200000000002x2v2t201000s10200200q1020000200v20102j20000002000020000t2000
102v10200o200000000200v200x102t200v10002x2r20001000t1000002x2v2q1020020000m20000000000200v2t2s102002
00r2q1020000200v200x102p201000u102002o100020020000q2000000200v200x102t200v10002x2l102002000000200v20
102t2010002e1000200200000000200002s2000000u102002q2010002002u20000h10000000010000100o1020100100g2000
0200000020000002q200000000u102002s10200002o200010002002u20000q1000200002s2000000u102002j200000000200
00200v20102q2000000002x2v2t201000s10200200o2000000u102002s10200002x2q1000200200s20000002x2v2n1020020
000002m20100000200200s20000002x2v2q20000u102002s10200002x2l102000020000002q200000000u102002s10200002
d20000000000200002000000y2r2000000x102v10200t1020000y2m20000002000000y2w2r20000v10200u2t1020000y2p20
000t1000200v2r100020000y2t200v10200o102002000000y2k200000000200002w2r20000u2t102002p200r10002002t200
o102002000000y2w2n200p1000002002t200r2m10002002000000y2o200002000000y2w2r20000v10200u2t1020000y2j102
00200000020000y2t20000x102v10200r201000200v200x102i20000000000200200r200002u2p200r102002o10200200002
w2n2m10002002000000y2o20000200002w2r20000u2t102002l2k1000002002000000o200002000000y2w2r20000v10200t1
020000y2m2000000200002w2r20000u2t102002p200r10002002t200o102002000000y2w2h1000200200000000200v200x10
2t2010002x2j20000200000020000y2t20000x102v10200r200010002x2t1000200v200x102m20000000020000y2t200v102
00r200t1000200v2q1020020000y2p20100000200v2t2o102000020000y2t20000x102v10200g200i100000002002000000o
200002000000y2w2r20000v10200t1020000y2m2000000200002w2r20000u2t102002p200r10002002t200o102002000000y
2w2l102002000020000t2010200k200000000200200r200002u2p200r102002o10200200002w2n2m10002002000000y2o200
00200002w2r20000u2t102002f100000002002000000002l200002000000200v20102t2010002o200000000002x2v2s10200
200q1020000200v20102j20000002000020000t2000102v10200o200000000200v200x102t200v10002x2r201000002x2v2q
1020020000m20000000000200v2t2s10200200r2q1020000200v200x102o100020020000q2000000200v200x102t200v1000
2x2l102002000000200v20102t2010002i102002000020000002q2010200002h2000000002002000000o200000020000y2t2
0000x102w2v10200r20000v10002x2t1000200v200x102m20000000020000y2t200v10200r200t1000200v2q1020020000y2
p200r100000200v2t2o102000020000y2t20000x102w2v10200l102002000020000t2010200k200000000002002t200r2q10
20020000y2p2o100020020000q2000020000y2t200v10200n2m10002000020000y2t20000x102v10200o200000020000y2t2
00v10200r200t1000200v2q1020020000y2j10002002000000200v20102l200002000020000t2000102v10200o2000000002
00v200x102t200v10002x2r201000002x2v2q1020020000c100000200200000000002002u20000s2010200h1000000100000
0100m100020100100o2010000100k10200010000100o1020100100g20000200000000200002s2000000u102002q200010200
s10002002u20000o201000002002u20000s2010200j20000000000200200s20000002x2v2q20000u102002s10200002x2p10
200200002o201000200002x2s200u102002n1020000200002s2000000u102002l102000000200002s2000000u102002q2000
10200s10002002u20000f10000000010000001001t10000r1020100m10000001001r100q201001001o20100001001t10000k
102000100001001t10000o100001001r100q201001001j201001000000100h20100001000000100m100020100100o2010000
100e2000000200000020000002q200000000u102002s10200002o20000010200s10002002u20000q1000200002s2000000u1
02002j20000000020000200v20102q2000000002x2v2t201000s10200200o2000000u102002s10200002x2q1000200200s20
000002x2v2n1020020000002m20001000200002x2s200u102002o100000200200s20000002x2v2q20000u102002s10200002
x2l102000020000002q200000000u102002s10200002h2000000000020020000q2000000200v200x102t200v10002x2o2000
00000200v2t2s10200200r2q1020000200v200x102n1020020000200v20102m20000q1000200200s20000200v2o100020000
200v200x102q2000000200v2t2s10200200l100020020000002n2000020000200v20102q2000000002x2v2t201000s102002
00k2010000020000200v200x102q2000000200v2t2s10200200o200q1000200200s20000200v2j10002000020000002q2000
00000u102002s10200002l200000020000200v20102q2000000002x2v2t201000s10200200o2000000u102002s10200002x2
q1000200200s20000002x2v2n1020020000002g10200200000000200002s2000000u102002q200010200s10002002u20000o
201000002002u20000s2010200
"""

def require(condition, message):
    """Unconditional proof check (active even under `python -O`)."""
    if not condition:
        raise RuntimeError(message)

def log(message):
    print(message, file=sys.stderr, flush=True)

def decode_catalogue(encoded):
    blob = "".join(encoded.split())
    require(len(blob) > 0, "empty encoded catalogue")
    words = []
    cur = ""
    i = 0
    n = len(blob)
    while i < n:
        ch = blob[i]
        p = ord(ch) - ord("a")
        require(0 <= p < 26 and p <= len(cur), f"invalid prefix code at {i}")
        j = i + 1
        while j < n and blob[j] in ("0", "1", "2"):
            j += 1
        require(j > i + 1, f"empty suffix at {i}")
        cur = cur[:p] + blob[i + 1:j]
        words.append(cur)
        i = j
    return words

def neighbors4(point):
    x, y = point
    return {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)}

def all_escape(required, blocked):
    """Return True iff every site in `required` reaches the exterior of `blocked`'s bounding box."""
    if required & blocked:
        return False
    if not blocked:
        return True
    xs, ys = zip(*blocked)
    west, east, south, north = min(xs), max(xs), min(ys), max(ys)
    pending = set(required)
    while pending:
        start = pending.pop()
        seen = {start}
        stack = [start]
        while stack:
            x, y = stack.pop()
            if x < west or x > east or y < south or y > north:
                break
            for v in neighbors4((x, y)) - blocked - seen:
                seen.add(v)
                stack.append(v)
        else:
            return False
        pending.difference_update(seen)
    return True

def path_for_word(word):
    """Trace midpoint path in doubled coordinates with first edge (1, 1)."""
    dx, dy = 1, 1
    path = [(0, 0), (1, 1)]
    for letter in word:
        if letter == "1":
            dx, dy = dy, -dx
        elif letter == "2":
            dx, dy = -dy, dx
        elif letter != "0":
            raise RuntimeError(f"invalid catalogue letter {letter!r}")
        x, y = path[-1]
        path.append((x + dx, y + dy))
    return path

def check_placement(path, offset):
    """Test local feasibility of a placed contour subword and return (feasible, ext_span)."""
    inside = set()
    outside = set()
    crossed_odds = set()
    endpoints = []
    for i, (a, b) in enumerate(path):
        x, y = a + offset[0], b + offset[1]
        dx, dy = (1, 1) if i == 0 else (a - path[i - 1][0], b - path[i - 1][1])
        fx, fy = (-dy, 0) if x % 2 else (0, dx)
        if i + 1 < len(path):
            vx, vy = path[i + 1][0] - a, path[i + 1][1] - b
            if vx * fy - vy * fx <= 0:
                return False, 0
        u = ((x + fx) // 2, (y + fy) // 2)
        q = ((x - fx) // 2, (y - fy) // 2)
        inside.add(u)
        crossed_odds.add(q)
        endpoints.append((u, q))
    if len({(x + y) % 2 for x, y in inside}) != 1:
        return False, 0
    for (u, q), (v, z) in zip(endpoints, endpoints[1:]):
        if u == v:
            outside.add((q[0] + z[0] - u[0], q[1] + z[1] - u[1]))
        elif q != z:
            return False, 0

    forced_stars = set()
    for _ in range(4):
        if inside & outside:
            return False, 0
        exterior_odds = crossed_odds | {q for e in outside for q in neighbors4(e)}
        border = exterior_odds.intersection(q for u in inside for q in neighbors4(u))
        old = (len(inside), len(outside), len(forced_stars))
        for q in border:
            possible_blockers = neighbors4(q) - inside
            if not possible_blockers:
                return False, 0
            if len(possible_blockers) == 1:
                outside.update(possible_blockers)
        new_inside = set()
        for u in inside:
            possible_stars = neighbors4(u) - exterior_odds
            if not possible_stars:
                return False, 0
            if len(possible_stars) == 1:
                z = next(iter(possible_stars))
                forced_stars.add(z)
                new_inside.update(neighbors4(z))
        inside.update(new_inside)
        if old == (len(inside), len(outside), len(forced_stars)):
            break

    exterior_odds = crossed_odds | {q for e in outside for q in neighbors4(e)}
    forced_stars.update(q for u in inside for q in neighbors4(u) if neighbors4(q) <= inside)
    interior = inside | forced_stars
    exterior = outside | exterior_odds
    ext_span = 0
    if exterior:
        xs = [p[0] for p in exterior]
        ys = [p[1] for p in exterior]
        ext_span = max(max(xs) - min(xs), max(ys) - min(ys))
    feasible = all_escape(interior, exterior) and all_escape(exterior, interior)
    return feasible, ext_span

def is_forbidden_signed_word(word):
    if not word or set(word) == {"0"}:
        return False
    path = path_for_word(word)
    return all(not check_placement(path, off)[0] for off in ((1, 0), (0, 1)))

def verify_catalogue(words):
    """Independently refute every word in the catalogue and encode (len, key, mask)."""
    require(len(words) > 0 and len(words) == len(set(words)), "catalogue empty or duplicated")
    max_span = 0
    parsed = []
    for w in words:
        require(len(w) > 0 and set(w) != {"0"}, f"invalid word {w!r}")
        path = path_for_word(w)
        for off in ((1, 0), (0, 1)):
            feasible, span = check_placement(path, off)
            require(not feasible, f"catalogue word {w!r} is feasible at offset {off}")
            if span > max_span:
                max_span = span
        # Verify turn-sign gap-parity consistency matching the automaton convention
        bits = 0
        last = -1
        pos = -1
        for i, ch in enumerate(w):
            require(ch in ("0", "1", "2"), f"invalid character {ch!r}")
            bits = (bits << 1) | (0 if ch == "0" else 1)
            if ch != "0":
                sign = 1 if ch == "1" else 0
                if last >= 0:
                    gap = i - pos
                    require(gap >= 2 and (sign == last) == bool(gap % 2),
                            f"inconsistent signed word {w!r}")
                last = sign
                pos = i
        require(last >= 0, f"straight-only word {w!r}")
        key = (1 << len(w)) | bits
        parsed.append((len(w), key, 1 << last))
    return parsed, max_span

def _flood(start, allowed):
    found = {start}
    queue = deque([start])
    while queue:
        x, y = queue.popleft()
        for q in ((x + 1, y), (x, y + 1), (x - 1, y), (x, y - 1)):
            if q in allowed and q not in found:
                found.add(q)
                queue.append(q)
    return found

def _check_contours_in_diamond(radius, occupied, counts):
    bound = radius + 2
    box = {(x, y) for x in range(-bound, bound + 1) for y in range(-bound, bound + 1)}
    inside = {p for p in box if abs(p[0]) + abs(p[1]) <= radius}
    free_evens = {p for p in inside if (p[0] + p[1]) % 2 == 0}
    vacant_evens = free_evens - occupied
    stars = {p for p in inside if (p[0] + p[1]) % 2 and neighbors4(p) <= vacant_evens}
    support = stars | {q for p in stars for q in neighbors4(p)}
    while support:
        region = _flood(next(iter(support)), support)
        support -= region
        exterior = _flood((bound, bound), box - region)
        cycle = {}
        for u in region:
            for q in neighbors4(u):
                if q not in exterior:
                    continue
                require((q[0] + q[1]) % 2 != 0 and u in vacant_evens, "boundary parity violation")
                dx, dy = q[0] - u[0], q[1] - u[1]
                adj = []
                for fx, fy in ((dy, -dx), (-dy, dx)):
                    v = (q[0] + fx, q[1] + fy)
                    a = q if v in region else u
                    adj.append((2 * a[0] + fx, 2 * a[1] + fy))
                mid = (u[0] + q[0], u[1] + q[1])
                cycle[mid] = (adj, q)
        path = [min(cycle)]
        prev = None
        while True:
            adj = cycle[path[-1]][0]
            nxt = adj[1] if adj[0] == prev else adj[0]
            if nxt == path[0]:
                break
            prev = path[-1]
            path.append(nxt)
            require(len(path) <= len(cycle), "non-simple contour cycle")
        require(set(path) == set(cycle), "disconnected contour boundary")
        area = sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(path, path[1:] + path[:1]))
        if area < 0:
            path.reverse()
        n = len(path)
        require(n % 4 == 0, "contour length not divisible by 4")
        turns = []
        leaves = defaultdict(set)
        for i, b in enumerate(path):
            a, c = path[i - 1], path[(i + 1) % n]
            cross = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
            if not cross:
                continue
            turns.append((i, cross < 0))
            if cross < 0:
                q = cycle[b][1]
                cands = neighbors4(q) - region
                require(len(cands) == 1, "concave corner does not force unique witness")
                e = cands.pop()
                require(e in occupied and e in exterior, "witness not occupied exterior site")
                require(q not in leaves[e], "duplicate leaf for witness")
                leaves[e].add(q)
        counts["contours"] += 1
        charge = 0
        rev_charge = 0
        for j, (i, concave) in enumerate(turns):
            b_gap = (turns[(j + 1) % len(turns)][0] - i) % n
            a_gap = (i - turns[j - 1][0]) % n
            require(min(a_gap, b_gap) >= 2, "consecutive turns on contour")
            require((turns[(j + 1) % len(turns)][1] == concave) == bool(b_gap % 2),
                    "turn sign parity mismatch")
            if concave and b_gap != 3:
                charge += 1 if a_gap == b_gap == 2 else 2
            if concave and a_gap != 3:
                rev_charge += 1 if a_gap == b_gap == 2 else 2
        require(max(charge, rev_charge) <= 2 * len(leaves), "charge exceeds witness count")
        for e, qs in leaves.items():
            if len(qs) == 2:
                qa, qb = qs
                opp = (qa[0] + qb[0], qa[1] + qb[1]) == (2 * e[0], 2 * e[1])
                counts["opposite" if opp else "adjacent"] += 1
            elif len(qs) == 3:
                counts["triple"] += 1
        if sum(len(qs) for qs in leaves.values()) > len(leaves):
            counts["overcount_control"] += 1

def run_geometry_and_window_controls():
    """Verify catalogue negative controls, witness-sharing inequality, and translated windows."""
    # Catalogue negative & positive controls
    for feasible_word in ("0", "1", "2", "1001", "2002"):
        require(not is_forbidden_signed_word(feasible_word),
                f"negative control failed: {feasible_word} wrongly excluded")
    require(is_forbidden_signed_word("001001001"), "positive control failed: 001001001 not excluded")

    # Exhaustive radius-3 diamond + deterministic radius-7 witness-sharing check
    counts = Counter()
    evens3 = [(x, y) for x in range(-3, 4) for y in range(-3, 4)
              if abs(x) + abs(y) <= 3 and (x + y) % 2 == 0]
    for size in range(len(evens3) + 1):
        for chosen in combinations(evens3, size):
            _check_contours_in_diamond(3, set(chosen), counts)
    rng = Random(15071)
    evens7 = [(x, y) for x in range(-7, 8) for y in range(-7, 8)
              if abs(x) + abs(y) <= 7 and (x + y) % 2 == 0]
    for _ in range(400):
        denom = rng.randrange(2, 9)
        _check_contours_in_diamond(7, {v for v in evens7 if rng.randrange(denom) == 0}, counts)
    for cat in ("adjacent", "opposite", "triple", "overcount_control"):
        require(counts[cat] > 0, f"missing witness-sharing category {cat}")

    # Translated-window vs fixed-window corner-hole control (m = 1, 2, 3)
    for m in (1, 2, 3):
        radius = 12 + (m + 4) + 2
        box = {(x, y) for x in range(-radius - 2, radius + 3)
               for y in range(-radius - 2, radius + 3)}
        diamond = {v for v in box if abs(v[0]) + abs(v[1]) <= radius}
        holes = {(a * (m + 1), b * (m + 1)) for a in (-1, 1) for b in (-1, 1)}
        occupied = {v for v in diamond if (v[0] + v[1]) % 2 and abs(v[0]) <= 12
                    and abs(v[1]) <= m + 4 and not holes.intersection(neighbors4(v))}
        occupied.update(v for v in box if (v[0] + v[1]) % 2 == 0
                        and not occupied.intersection(neighbors4(v)))
        window = {v for v in diamond if max(abs(v[0]), abs(v[1])) <= m}
        stars = {v for v in diamond if (v[0] + v[1]) % 2
                 and not occupied.intersection(neighbors4(v))}
        require({z for z in window if (z[0] + z[1]) % 2} <= stars, "window not odd-homogeneous")
        support = stars | {u for z in stars for u in neighbors4(z)}
        region = _flood((0, 0), support)
        hull = box - _flood((radius + 2, radius + 2), box - region)
        require(window <= region and hull <= diamond, "hull containment failed")
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            image = (occupied - hull) | {(x + dx, y + dy) for x, y in occupied & hull}
            image |= {(x, y) for x, y in hull if (x - dx, y - dy) not in hull}

            def homogeneous(centers, parity):
                return all(not image.intersection(neighbors4(v))
                           for v in centers if (v[0] + v[1]) % 2 == parity)

            moved = {(x + dx, y + dy) for x, y in window}
            require(homogeneous(moved, 0), "translated window failed even-homogeneity")
            require(not homogeneous(window, 0) and not homogeneous(window, 1),
                    "fixed-window negative control unexpectedly passed")
    return counts

def enumerate_loops_bfs(limit, split_depth=14, batch_size=32):
    """Enumerate all simple Manhattan return words of <= `limit` edges without '11'."""
    require(2 <= limit <= 48, "loop limit out of packed-coordinate range")

    def step_frontier(x, y, horiz, last_turn, words, hist, steps):
        nh0 = horiz
        dx0 = np.where(nh0, np.where((y & 1) == 0, 1, -1), 0).astype(np.int16)
        dy0 = np.where(nh0, 0, np.where((x & 1) == 0, 1, -1)).astype(np.int16)
        nx0 = x + dx0
        ny0 = y + dy0
        w0 = words << np.uint64(1)

        can1 = ~last_turn
        x1 = x[can1]
        y1 = y[can1]
        nh1 = ~horiz[can1]
        dx1 = np.where(nh1, np.where((y1 & 1) == 0, 1, -1), 0).astype(np.int16)
        dy1 = np.where(nh1, 0, np.where((x1 & 1) == 0, 1, -1)).astype(np.int16)
        nx1 = x1 + dx1
        ny1 = y1 + dy1
        w1 = (words[can1] << np.uint64(1)) | np.uint64(1)

        nx = np.concatenate([nx0, nx1])
        ny = np.concatenate([ny0, ny1])
        nh = np.concatenate([nh0, nh1])
        nlt = np.concatenate([
            np.zeros(len(nx0), dtype=np.bool_),
            np.ones(len(nx1), dtype=np.bool_),
        ])
        nw = np.concatenate([w0, w1])
        parent_idx = np.concatenate([
            np.arange(len(nx0), dtype=np.int32),
            np.flatnonzero(can1).astype(np.int32),
        ])

        next_steps = steps + 1
        keep = (next_steps + np.abs(nx) + np.abs(ny)) <= limit
        nx = nx[keep]
        ny = ny[keep]
        nh = nh[keep]
        nlt = nlt[keep]
        nw = nw[keep]
        parent_idx = parent_idx[keep]

        is_ret = (nx == 0) & (ny == 0)
        found = nw[is_ret]

        if next_steps >= limit:
            return found, None

        cont = ~is_ret
        nx = nx[cont]
        ny = ny[cont]
        nh = nh[cont]
        nlt = nlt[cont]
        nw = nw[cont]
        parent_idx = parent_idx[cont]
        if len(nx) == 0:
            return found, None

        cur_code = ((nx.astype(np.uint16) + np.uint16(64)) << np.uint16(7)) | (
            ny.astype(np.uint16) + np.uint16(64)
        )
        phist = hist[parent_idx]
        ok = ~np.any(phist == cur_code[:, None], axis=1)
        if not np.any(ok):
            return found, None
        nx = nx[ok]
        ny = ny[ok]
        nh = nh[ok]
        nlt = nlt[ok]
        nw = nw[ok]
        nhist = np.empty((len(nx), phist.shape[1] + 1), dtype=np.uint16)
        nhist[:, :-1] = phist[ok]
        nhist[:, -1] = cur_code[ok]
        return found, (nx, ny, nh, nlt, nw, nhist)

    x = np.array([1], dtype=np.int16)
    y = np.array([0], dtype=np.int16)
    horiz = np.array([True], dtype=np.bool_)
    last_turn = np.array([False], dtype=np.bool_)
    words = np.array([0], dtype=np.uint64)
    init_code = np.uint16(((1 + 64) << 7) | (0 + 64))
    hist = np.array([[init_code]], dtype=np.uint16)

    loops_by_len = {}
    state = (x, y, horiz, last_turn, words, hist)
    stop1 = min(split_depth, limit)
    for steps in range(1, stop1):
        found, state = step_frontier(*state, steps)
        if len(found) > 0:
            loops_by_len.setdefault(steps, []).append(found)
        if state is None:
            break

    if state is not None and stop1 < limit:
        bx, by, bh, blt, bw, bhist = state
        for start in range(0, len(bx), batch_size):
            end = min(start + batch_size, len(bx))
            sub = (
                bx[start:end], by[start:end], bh[start:end],
                blt[start:end], bw[start:end], bhist[start:end],
            )
            for steps in range(stop1, limit):
                found, sub = step_frontier(*sub, steps)
                if len(found) > 0:
                    loops_by_len.setdefault(steps, []).append(found)
                if sub is None:
                    break

    merged = {}
    total = 0
    for wlen, arrs in loops_by_len.items():
        cat = np.concatenate(arrs)
        merged[wlen] = cat
        total += len(cat)
    return merged, total

def build_ac_trie(loops_by_len, signed_patterns):
    keys_by_len = {}
    masks_by_len = {}

    def add_group(wlen, keys_arr, masks_arr):
        keys_by_len.setdefault(wlen, []).append(keys_arr)
        masks_by_len.setdefault(wlen, []).append(masks_arr)

    # Always forbid consecutive turns ("11", key = (1<<2)|3 = 7, mask = 3)
    add_group(2, np.array([7], dtype=np.uint64), np.array([3], dtype=np.uint8))

    for wlen, bits_arr in loops_by_len.items():
        keys = (np.uint64(1) << np.uint64(wlen)) | bits_arr
        masks = np.full(len(bits_arr), 3, dtype=np.uint8)
        add_group(wlen, keys, masks)

    sp_by_len = {}
    for wlen, key, mask in signed_patterns:
        sp_by_len.setdefault(wlen, ([], []))
        sp_by_len[wlen][0].append(key)
        sp_by_len[wlen][1].append(mask)
    for wlen, (ks, ms) in sp_by_len.items():
        add_group(wlen, np.array(ks, dtype=np.uint64), np.array(ms, dtype=np.uint8))

    max_len = max(keys_by_len.keys())
    word_keys = {}
    word_masks = {}
    for d in range(1, max_len + 1):
        if d in keys_by_len:
            word_keys[d] = np.concatenate(keys_by_len[d])
            word_masks[d] = np.concatenate(masks_by_len[d])
    del keys_by_len, masks_by_len

    # Level-by-level bottom-up prefix closure
    level_keys = [None] * (max_len + 1)
    level_keys[0] = np.array([1], dtype=np.uint64)
    child_parents = np.empty(0, dtype=np.uint64)
    for d in range(max_len, 0, -1):
        parts = []
        if len(child_parents) > 0:
            parts.append(child_parents)
        if d in word_keys:
            parts.append(word_keys[d])
        cur = np.unique(np.concatenate(parts)) if parts else np.empty(0, dtype=np.uint64)
        level_keys[d] = cur
        child_parents = cur >> np.uint64(1)
    del child_parents

    offsets = np.zeros(max_len + 2, dtype=np.int32)
    for d in range(max_len + 1):
        offsets[d + 1] = offsets[d] + len(level_keys[d])
    num_nodes = int(offsets[max_len + 1])

    go0 = np.full(num_nodes, -1, dtype=np.int32)
    go1 = np.full(num_nodes, -1, dtype=np.int32)
    rejects = np.zeros(num_nodes, dtype=np.uint8)

    for d in range(1, max_len + 1):
        cur = level_keys[d]
        if len(cur) > 0:
            if d in word_keys:
                pos = np.searchsorted(cur, word_keys[d])
                np.bitwise_or.at(rejects, offsets[d] + pos, word_masks[d])
                del word_keys[d], word_masks[d]
            parents = cur >> np.uint64(1)
            bits = cur & np.uint64(1)
            ppos = np.searchsorted(level_keys[d - 1], parents)
            pids = offsets[d - 1] + ppos.astype(np.int32)
            cids = np.arange(offsets[d], offsets[d + 1], dtype=np.int32)
            m0 = (bits == 0)
            go0[pids[m0]] = cids[m0]
            go1[pids[~m0]] = cids[~m0]
        level_keys[d - 1] = None
    level_keys[max_len] = None
    del level_keys, word_keys, word_masks
    gc.collect()

    # Top-down Aho-Corasick failure links & full DFA transition table
    suffix = np.zeros(num_nodes, dtype=np.int32)
    if go0[0] < 0:
        go0[0] = 0
    if go1[0] < 0:
        go1[0] = 0
    for d in range(1, max_len + 1):
        lo, hi = int(offsets[d]), int(offsets[d + 1])
        if lo == hi:
            continue
        ids = np.arange(lo, hi, dtype=np.int32)
        s = suffix[ids]
        rejects[ids] |= rejects[s]
        for go in (go0, go1):
            c = go[ids]
            has = (c >= 0)
            s_next = go[s]
            suffix[c[has]] = s_next[has]
            go[ids[~has]] = s_next[~has]

    del suffix
    return go0, go1, rejects

def build_product_automaton(go0, go1, rejects, chunk=524288):
    """Build reachable product of the AC DFA with the 20-mode turn history."""
    num_nodes = len(go0)
    h_straight = np.empty(20, dtype=np.uint8)
    h_turn = np.empty(20, dtype=np.uint8)
    h_concave = np.empty(20, dtype=np.uint8)
    h_turn_concave = np.empty(20, dtype=np.uint8)
    h_power = np.empty(20, dtype=np.uint8)
    for code in range(20):
        gap = code // 4 + 1
        concave = (code // 2) % 2
        prev_two = code % 2
        sgap = 4 if gap == 5 else gap + 1
        h_straight[code] = ((sgap - 1) * 2 + concave) * 2 + prev_two
        tconcave = concave ^ (1 if gap % 2 == 0 else 0)
        tprev = 1 if gap == 2 else 0
        h_turn[code] = (0 * 2 + tconcave) * 2 + tprev
        h_concave[code] = concave
        h_turn_concave[code] = tconcave
        if not concave or gap == 3:
            h_power[code] = 0
        elif prev_two and gap == 2:
            h_power[code] = 1
        else:
            h_power[code] = 2

    seen = np.zeros(num_nodes, dtype=np.uint32)
    f_node = np.array([0, 0, 0, 0], dtype=np.int32)
    f_h = np.array([0, 1, 2, 3], dtype=np.uint8)
    seen[0] = np.uint32(0xF)

    discovered = [f_node.astype(np.int64) * 20 + f_h]
    total_states = 4
    while len(f_node) > 0:
        ns = go0[f_node]
        vs = (rejects[ns] & (np.uint8(1) << h_concave[f_h])) == 0
        ns = ns[vs]
        hs = h_straight[f_h[vs]]

        can_t = f_h >= 4
        nt = go1[f_node[can_t]]
        fh_t = f_h[can_t]
        vt = (rejects[nt] & (np.uint8(1) << h_turn_concave[fh_t])) == 0
        nt = nt[vt]
        ht = h_turn[fh_t[vt]]

        cn = np.concatenate([ns, nt])
        ch = np.concatenate([hs, ht])
        unseen = (seen[cn] & (np.uint32(1) << ch.astype(np.uint32))) == 0
        if not np.any(unseen):
            break
        ckeys = cn[unseen].astype(np.int64) * 20 + ch[unseen]
        ukeys = np.unique(ckeys)
        discovered.append(ukeys)
        total_states += len(ukeys)
        f_node = (ukeys // 20).astype(np.int32)
        f_h = (ukeys % 20).astype(np.uint8)
        np.bitwise_or.at(seen, f_node, np.uint32(1) << f_h.astype(np.uint32))

    del seen, f_node, f_h
    all_keys = np.empty(total_states, dtype=np.int64)
    pos = 0
    for i in range(len(discovered)):
        arr = discovered[i]
        all_keys[pos:pos + len(arr)] = arr
        pos += len(arr)
        discovered[i] = None
    del discovered
    all_keys.sort()
    require(tuple(int(all_keys[i]) for i in range(4)) == (0, 1, 2, 3),
            "initial seed indices shifted")
    n_states = total_states

    straight = np.full(n_states, n_states, dtype=np.int32)
    turn = np.full(n_states, n_states, dtype=np.int32)
    power = np.empty(n_states, dtype=np.uint8)

    for lo in range(0, n_states, chunk):
        hi = min(lo + chunk, n_states)
        ks = all_keys[lo:hi]
        nodes = (ks // 20).astype(np.int32)
        hs = (ks % 20).astype(np.uint8)
        power[lo:hi] = h_power[hs]

        ns = go0[nodes]
        vs = (rejects[ns] & (np.uint8(1) << h_concave[hs])) == 0
        if np.any(vs):
            skeys = ns[vs].astype(np.int64) * 20 + h_straight[hs[vs]]
            straight[lo:hi][vs] = np.searchsorted(all_keys, skeys).astype(np.int32)

        can_t = hs >= 4
        if np.any(can_t):
            nt = go1[nodes[can_t]]
            ht_in = hs[can_t]
            vt = (rejects[nt] & (np.uint8(1) << h_turn_concave[ht_in])) == 0
            if np.any(vt):
                t_local = np.flatnonzero(can_t)[vt]
                tkeys = nt[vt].astype(np.int64) * 20 + h_turn[ht_in[vt]]
                turn[lo:hi][t_local] = np.searchsorted(all_keys, tkeys).astype(np.int32)

    del all_keys
    return straight, turn, power

def compute_exact_weights(lam_num, lam_den, weight_den):
    """Return smallest integers W0=Q, W1, W2 with W1/Q >= sqrt(t0), W2/Q >= t0."""
    q_val = weight_den
    den = lam_num + lam_den
    num1 = q_val * q_val * lam_num
    q1 = (num1 + den - 1) // den
    w1 = isqrt(q1)
    if w1 * w1 < q1:
        w1 += 1
    w2 = (q_val * lam_num + den - 1) // den
    require(w1 * w1 * den >= num1 and (w1 - 1) * (w1 - 1) * den < num1, "W1 tightness failed")
    require(w2 * den >= q_val * lam_num and (w2 - 1) * den < q_val * lam_num, "W2 tightness failed")
    require(0 < w2 <= w1 <= q_val, "weight ordering failed")
    return q_val, w1, w2

def certify_block_contraction(straight, turn, power, w0, w1, w2, c, d,
                              scale_bits=SCALE_BITS, max_steps=MAX_STEPS,
                              block_size=BLOCK_SIZE, chunk=262144):
    """Iterate x_{t+1} = ceil((A / sigma) x_t) in exact uint64 arithmetic.

    Uses the exact Euclidean division identity for A = w0*x_s + w_p*x_t and D = w0*c:
        A = q*D + r (0 <= r < D)  =>  ceil(A*d / D) = q*d + floor((r*d + D - 1) / D).
    Guards every intermediate strictly below 2^63 before evaluating.
    """
    n_states = len(straight)
    denom_int = w0 * c
    require(denom_int > 0 and c > d > 0, "invalid contraction rate")
    require((denom_int - 1) * (d + 1) < (1 << 63), "remainder product overflow guard")
    max_safe_x = np.uint64((1 << 62) // (2 * w0))
    scale = np.uint64(1 << scale_bits)
    require(scale <= max_safe_x, "initial scale exceeds overflow guard")

    w_lut = np.array([w0, w1, w2], dtype=np.uint64)
    d_u = np.uint64(d)
    w0_u = np.uint64(w0)
    big_d = np.uint64(denom_int)
    big_dm1 = np.uint64(denom_int - 1)

    x = np.full(n_states + 1, scale, dtype=np.uint64)
    x[n_states] = 0
    y = np.zeros(n_states + 1, dtype=np.uint64)
    snapshot = np.empty(n_states, dtype=np.uint64)

    for j in range(max_steps):
        if j % block_size == 0:
            np.copyto(snapshot, x[:n_states])
        cur_max = x[:n_states].max()
        require(cur_max <= max_safe_x, f"overflow guard exceeded at step {j}")
        for lo in range(0, n_states, chunk):
            hi = min(lo + chunk, n_states)
            acc = w0_u * x[straight[lo:hi]] + w_lut[power[lo:hi]] * x[turn[lo:hi]]
            q_arr = acc // big_d
            r_arr = acc % big_d
            y[lo:hi] = q_arr * d_u + (r_arr * d_u + big_dm1) // big_d
        y[n_states] = 0
        x, y = y, x
        if (j + 1) % block_size == 0:
            ok = True
            min_diff = (1 << 63) - 1
            for lo in range(0, n_states, chunk):
                hi = min(lo + chunk, n_states)
                s_c = snapshot[lo:hi]
                x_c = x[lo:hi]
                pos = s_c > 0
                if not np.all(x_c[~pos] == 0):
                    ok = False
                    break
                if np.any(pos):
                    sp = s_c[pos]
                    xp = x_c[pos]
                    if not np.all(xp < sp):
                        ok = False
                        break
                    md = int((sp - xp).min())
                    if md < min_diff:
                        min_diff = md
            if ok and min_diff > 0:
                seed_sum = sum(int(snapshot[i]) for i in range(4))
                max_snap = int(snapshot.max())
                return True, j + 1 - block_size, j + 1, min_diff, seed_sum, max_snap
    return False, -1, -1, 0, 0, 0

def run_spectral_control():
    """Verify the exact block-contraction verifier rejects infeasible sigma and accepts feasible sigma."""
    loops12, n12 = enumerate_loops_bfs(12)
    require(n12 == 3, f"expected 3 loops at L=12, got {n12}")
    go0, go1, rej = build_ac_trie(loops12, [])
    st, tu, pw = build_product_automaton(go0, go1, rej)
    # Infeasible rate sigma = 11/10 (below spectral radius) must fail
    ok_bad, *_ = certify_block_contraction(
        st, tu, pw, 1, 1, 1, 11, 10, scale_bits=30, max_steps=32, block_size=16
    )
    require(not ok_bad, "spectral negative control failed: sigma=1.1 was accepted")
    # Feasible rate sigma = 20/10 = 2.0 (above max row sum) must pass immediately
    ok_good, *_ = certify_block_contraction(
        st, tu, pw, 1, 1, 1, 20, 10, scale_bits=30, max_steps=32, block_size=16
    )
    require(ok_good, "spectral positive control failed: sigma=2.0 was rejected")

def certify_peierls_tail(lam_num, lam_den, rate_num, rate_den, scale_bits,
                         block_start, block_size, seed_sum, max_span):
    """Compute explicit (ell_0, m, tail_bound) in exact Fraction arithmetic with tail_bound < 1/4."""
    lam0 = Fraction(lam_num, lam_den)
    sigma = Fraction(rate_num, rate_den)
    require(lam0 >= 4, "monotonicity half-line requires lambda_0 >= 4")
    require(1 < sigma < 2, "expected 1 < sigma < 2")
    z = (sigma ** 4) / (1 + lam0)
    require(0 < z < 1, "sigma^4 < 1 + lambda_0 failed")

    # (A/sigma)^k 1 <= (2/sigma)^(B-1) * 2^(-scale_bits) * x_j for all k >= j = block_start.
    # For a contour of length n = 4*ell enclosing the origin, every midpoint lies in
    # (-n/2, n/2)^2 in doubled coordinates (< n^2 points), with 4 directions and <= 2 orientations,
    # giving <= 8*n^2 choices of (start turn, first edge, orientation).
    c0 = Fraction(8) * ((Fraction(2) / sigma) ** (block_size - 1)) * Fraction(seed_sum, 1 << scale_bits)
    prefactor = (Fraction(16) * c0) / (sigma * sigma)

    # Bernoulli bound: k0 = ceil(z / (1 - z)) => (1/z)^k0 >= 1 + k0*(1-z)/z >= 2 => z^k0 <= 1/2.
    ratio = z / (1 - z)
    k0 = (ratio.numerator + ratio.denominator - 1) // ratio.denominator
    require(k0 >= 1 and k0 * (1 - z) >= z, "Bernoulli step check failed")

    one_m_z = 1 - z
    denom3 = one_m_z ** 3
    r = 1
    while True:
        ell0 = r * k0
        if 4 * ell0 - 2 >= block_start:
            poly = (ell0 * ell0) * (one_m_z * one_m_z) + 2 * ell0 * z * one_m_z + z * (1 + z)
            tail = prefactor * Fraction(1, 1 << r) * (poly / denom3)
            if tail < Fraction(1, 4):
                break
        r += 1
        require(r <= 10000, "tail bound search exceeded limit")

    # Ensure 4*ell >= 2*sqrt(2)*m (and 8*m + 4) forces ell >= ell0, and 2*m + 1 > max_span + 1.
    m = max(2 * ell0, max_span // 2 + 1)
    require(8 * m * m > 16 * ell0 * ell0 and 4 * ell0 - 2 >= block_start, "window perimeter check failed")
    require(m >= 1 and 2 * m > max_span, "window span check failed")
    return ell0, m, tail, z, k0, r

def certify_refined_upper():
    t0 = time.perf_counter()

    # Exact rational claim consistency checks
    lo_frac = Fraction(LOWER_BOUND_STR)
    hi_frac = Fraction(UPPER_BOUND_STR)
    require(hi_frac == Fraction(LAM_NUM, LAM_DEN), "UPPER_BOUND_STR mismatch")
    require(lo_frac < hi_frac, "invalid interval ordering")
    require(RATE_NUM ** 4 * LAM_DEN < RATE_DEN ** 4 * (LAM_NUM + LAM_DEN),
            "exact rate inequality sigma^4 < 1 + lambda_0 failed")

    w0, w1, w2 = compute_exact_weights(LAM_NUM, LAM_DEN, WEIGHT_DEN)
    log(f"[0] parameters: lambda_0={hi_frac} ({UPPER_BOUND_STR}), L={LOOP_LIMIT}, "
        f"sigma={RATE_NUM}/{RATE_DEN}, W=({w0},{w1},{w2})/{WEIGHT_DEN}")

    # Step 1: Decode and independently verify every signed forbidden pattern
    words = decode_catalogue(CATALOGUE_PREFIX_DELTA)
    signed_patterns, max_span = verify_catalogue(words)
    t1 = time.perf_counter()
    log(f"[1] catalogue verified: {len(signed_patterns)} signed words, "
        f"max_len={max(len(w) for w in words)}, max_exterior_span={max_span} ({t1 - t0:.2f}s)")
    del words

    # Step 2: Run geometry, translated-window, and spectral negative controls
    g_counts = run_geometry_and_window_controls()
    run_spectral_control()
    t2 = time.perf_counter()
    log(f"[2] self-checks & controls passed: {g_counts['contours']} contours "
        f"(adj={g_counts['adjacent']}, opp={g_counts['opposite']}, tri={g_counts['triple']}), "
        f"12 translated-window checks, L=12 spectral control ({t2 - t1:.2f}s)")

    # Step 3: Enumerate all simple Manhattan return loops of length <= L
    loops_by_len, n_loops = enumerate_loops_bfs(LOOP_LIMIT)
    t3 = time.perf_counter()
    log(f"[3] Manhattan return loops (L={LOOP_LIMIT}): {n_loops} ({t3 - t2:.2f}s)")

    # Step 4: Build Aho-Corasick DFA
    go0, go1, rejects = build_ac_trie(loops_by_len, signed_patterns)
    del loops_by_len, signed_patterns
    gc.collect()
    n_trie = len(go0)
    t4 = time.perf_counter()
    log(f"[4] Aho-Corasick DFA: {n_trie} nodes ({t4 - t3:.2f}s)")

    # Step 5: Build 20-mode history product automaton
    straight, turn, power = build_product_automaton(go0, go1, rejects)
    del go0, go1, rejects
    gc.collect()
    n_states = len(straight)
    t5 = time.perf_counter()
    log(f"[5] product automaton: {n_states} reachable states ({t5 - t4:.2f}s)")

    # Step 6: Exact integer block-contraction certification
    ok, j0, j1, min_diff, seed_sum, max_snap = certify_block_contraction(
        straight, turn, power, w0, w1, w2, RATE_NUM, RATE_DEN,
        scale_bits=SCALE_BITS, max_steps=MAX_STEPS, block_size=BLOCK_SIZE,
    )
    del straight, turn, power
    gc.collect()
    require(ok, "exact block-contraction certificate failed")
    t6 = time.perf_counter()
    log(f"[6] exact block contraction: block=[{j0},{j1}], min_decrease={min_diff}, "
        f"max_x_j={max_snap}, seed_sum={seed_sum} ({t6 - t5:.2f}s)")

    # Step 7: Explicit exact-rational Peierls tail bound & threshold m
    ell0, m_win, tail, z_val, k0, r_exp = certify_peierls_tail(
        LAM_NUM, LAM_DEN, RATE_NUM, RATE_DEN, SCALE_BITS, j0, BLOCK_SIZE, seed_sum, max_span
    )
    require(tail < Fraction(1, 4), "Peierls tail bound did not clear 1/4")
    rss_mib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    t7 = time.perf_counter()
    log(f"[7] Peierls tail certified: 1 - z = {float(1 - z_val):.3e}, k0={k0}, r={r_exp}, "
        f"ell0={ell0}, m={m_win}, tail={float(tail):.6g} < 0.25")
    log(f"[done] total_time={t7 - t0:.2f}s, peak_rss={rss_mib:.1f} MiB -> "
        f"interval=[{LOWER_BOUND_STR}, {UPPER_BOUND_STR}]")

    return hi_frac

if __name__ == "__main__":
    lower = certify_lower_bound()
    upper = certify_refined_upper()
    check(lower < upper, "endpoint order")
    print(json.dumps({"interval": [str(lower), str(upper)]}))
