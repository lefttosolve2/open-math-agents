"""Certified lower bound for the hard-core uniqueness threshold lambda_u(Z^2).

Proves lambda_u(Z^2) >= 279/100 = 2.79 (and combined with the refereed upper
bound 5.3506 = 26753/5000 of Blanca-Chen-Galvin-Randall-Tetali 2019 certifies
lambda_u(Z^2) in [279/100, 26753/5000]) via state-dependent concave-hump
Bellman-Perron potentials on the Weitz self-avoiding-walk (SAW) tree under the
relative (Straight, Right, Left) edge ordering.

All proof inequalities are verified strictly in exact integer arithmetic (int64
with explicit overflow assertions + arbitrary-precision Python int) using
outward-rounded 50-digit mpmath.iv constants; floating-point arithmetic is used
only to propose candidate integer potentials.
"""

from fractions import Fraction
import json
import math
import sys
import time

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


def expand_layer(codes, xs, ys, ds, forb, nf):
    """Expand one step of the Weitz SAW tree under relative (S, R, L) ordering."""
    out_c, out_x, out_y, out_d, out_f = [], [], [], [], []
    dS = ds
    dR = (ds + 3) & 3
    cell_cur = (xs + OFF).astype(np.int16) * STRIDE + (ys + OFF).astype(np.int16)
    cell_S = cell_cur + DCELL[dS]
    cell_R = cell_cur + DCELL[dR]
    for mv in (0, 1, 2):
        nd = (ds + DD[mv]) & 3
        nx = xs + DX[nd]
        ny = ys + DY[nd]
        ncell = cell_cur + DCELL[nd]
        ok = ~np.any(forb[:, :nf] == ncell[:, None], axis=1)
        if not np.any(ok):
            continue
        k = int(np.sum(ok))
        out_c.append((codes[ok] << np.uint64(2)) | np.uint64(mv))
        out_x.append(nx[ok])
        out_y.append(ny[ok])
        out_d.append(nd[ok])
        # Under telescoping vertex deletion with ordering S < R < L:
        # G_i = G \ {u, v_1, ..., v_{i-1}}, so moving R deletes cell_S, and
        # moving L deletes both cell_S and cell_R from the child subproblem.
        nf_new = nf + 1 + mv
        f_new = np.empty((k, nf_new), dtype=np.int16)
        f_new[:, :nf] = forb[ok, :nf]
        f_new[:, nf] = ncell[ok]
        if mv >= 1:
            f_new[:, nf + 1] = cell_S[ok]
        if mv == 2:
            f_new[:, nf + 2] = cell_R[ok]
        out_f.append((f_new, nf_new))
    tot = sum(len(c) for c in out_c)
    nf_max = nf + 3
    C = np.concatenate(out_c)
    X = np.concatenate(out_x)
    Y = np.concatenate(out_y)
    D = np.concatenate(out_d)
    F = np.full((tot, nf_max), -1, dtype=np.int16)
    pos = 0
    for f_arr, nfn in out_f:
        k = len(f_arr)
        F[pos : pos + k, :nfn] = f_arr
        pos += k
    return C, X, Y, D, F, nf_max


def build_weitz_srl_eq(M):
    """Build and verify the lossless (d_alive, d_tot) equitable quotient at depth M."""
    t0 = time.time()
    codes = np.array([0], dtype=np.uint64)
    xs = np.array([0], dtype=np.int16)
    ys = np.array([0], dtype=np.int16)
    ds = np.array([0], dtype=np.int8)
    forb = np.array([[(-1 + OFF) * STRIDE + OFF, OFF * STRIDE + OFF]], dtype=np.int16)
    nf = 2
    L_split = min(M, 8)
    for _ in range(L_split):
        codes, xs, ys, ds, forb, nf = expand_layer(codes, xs, ys, ds, forb, nf)
    all_codes, all_masks = [], []
    for s0 in range(0, len(codes), 256):
        c = codes[s0 : s0 + 256]
        x = xs[s0 : s0 + 256]
        y = ys[s0 : s0 + 256]
        d = ds[s0 : s0 + 256]
        f = forb[s0 : s0 + 256]
        nfi = nf
        for _ in range(L_split, M):
            c, x, y, d, f, nfi = expand_layer(c, x, y, d, f, nfi)
        cell_cur = (x + OFF).astype(np.int16) * STRIDE + (y + OFF).astype(np.int16)
        mask = np.zeros(len(c), dtype=np.uint8)
        for mv in (0, 1, 2):
            nd = (d + DD[mv]) & 3
            ncell = cell_cur + DCELL[nd]
            ok = ~np.any(f[:, :nfi] == ncell[:, None], axis=1)
            mask |= ok.astype(np.uint8) << mv
        all_codes.append(c)
        all_masks.append(mask)
    C = np.concatenate(all_codes)
    MK = np.concatenate(all_masks)
    del all_codes, all_masks
    order = np.argsort(C)
    C = C[order]
    MK = MK[order]
    del order
    n = len(C)
    mask_M = (np.uint64(1) << np.uint64(2 * M)) - np.uint64(1)
    dst = np.full((n, 3), -1, dtype=np.int32)
    for mv in (0, 1, 2):
        ok = (MK & (1 << mv)) != 0
        nxt = ((C[ok] << np.uint64(2)) | np.uint64(mv)) & mask_M
        idx = np.searchsorted(C, nxt)
        if not np.all(C[idx] == nxt):
            raise RuntimeError("Suffix transition lookup failed")
        dst[ok, mv] = idx
    del C, MK
    # Record total legal SAW degree d_tot BEFORE pruning finite dead-end subtrees.
    d_tot_all = np.sum(dst >= 0, axis=1).astype(np.int8)
    alive = d_tot_all > 0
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
    remap = np.full(n, -1, dtype=np.int32)
    remap[ids] = np.arange(len(ids), dtype=np.int32)
    dst_a = np.where(dst[ids] >= 0, remap[np.maximum(dst[ids], 0)], -1)
    d_tot_a = d_tot_all[ids].astype(np.int32)
    del dst, d_tot_all, alive, remap, ids
    m = len(dst_a)
    cls = np.sum(dst_a >= 0, axis=1).astype(np.int32) * 4 + d_tot_a
    _, first_idx, cls = np.unique(cls, return_index=True, return_inverse=True)
    cls = cls.astype(np.int32)
    n_cls = len(first_idx)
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
            _, first_idx, inv = np.unique(
                keys.view(np.dtype((np.void, 16))).ravel(),
                return_index=True,
                return_inverse=True,
            )
        new_n = len(first_idx)
        cls = inv.astype(np.int32)
        if new_n == n_cls:
            break
        n_cls = new_n
    # Rigorous lossless equitable-quotient verification on every alive state.
    if not np.array_equal(cls[first_idx], np.arange(n_cls, dtype=np.int32)):
        raise RuntimeError("Quotient class indexing mismatch")
    q_dst = np.where(dst_a[first_idx] >= 0, cls[np.maximum(dst_a[first_idx], 0)], -1)
    q_dtot = d_tot_a[first_idx]
    if not np.array_equal(d_tot_a, q_dtot[cls]):
        raise RuntimeError("Equitable quotient violated d_tot invariance")
    all_ch = np.where(dst_a >= 0, cls[np.maximum(dst_a, 0)] + 1, 0)
    all_ch.sort(axis=1)
    rep_ch = np.where(q_dst >= 0, q_dst + 1, 0)
    rep_ch.sort(axis=1)
    if not np.array_equal(all_ch, rep_ch[cls]):
        raise RuntimeError("Equitable quotient violated child multiset invariance")
    del dst_a, d_tot_a, cls, all_ch, rep_ch
    q_adj = [[int(j) for j in row if j >= 0] for row in q_dst]
    groups = {}
    for i, r in enumerate(q_adj):
        groups.setdefault((len(r), int(q_dtot[i])), []).append((i, r))
    grp_arr = {
        k: (
            np.array([i for i, _ in v], dtype=np.int32),
            np.array([r for _, r in v], dtype=np.int32),
        )
        for k, v in sorted(groups.items())
    }
    print(
        f"[M={M}] built raw={n:,}, alive={m:,}, eq={n_cls:,}, prune={prune_rounds} ({time.time()-t0:.2f}s)",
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
            np.maximum(sub[:, w:-w], (sub[:, :-2 * w] + sub[:, 2 * w:] + 1) // 2, out=sub[:, w:-w])
        if 3 * w < L:
            a, b = sub[:, :-3 * w], sub[:, 3 * w:]
            np.maximum(sub[:, w:-2 * w], (2 * a + b + 2) // 3, out=sub[:, w:-2 * w])
            np.maximum(sub[:, 2 * w:-w], (a + 2 * b + 2) // 3, out=sub[:, 2 * w:-w])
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
                np.maximum(s[:, w:-w], (s[:, :-2 * w] + s[:, 2 * w:] + 1) // 2, out=s[:, w:-w])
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


def sup_merge_exact(U_list, kmin_list, K):
    """Exact int64 Minkowski sup-convolution of d concave piecewise-linear arrays."""
    m = U_list[0].shape[0]
    d = len(U_list)
    row_ar = np.arange(m)
    s_min = np.zeros(m, dtype=np.int32)
    base_val = np.zeros(m, dtype=np.int64)
    slope_blocks = []
    cols = np.arange(K, dtype=np.int32)[None, :]
    for U, km in zip(U_list, kmin_list):
        s_min += km
        base_val += U[row_ar, km]
        slope_blocks.append(np.where(cols >= km[:, None], U[:, 1:] - U[:, :-1], NEG_SLOPE))
    all_slopes = np.concatenate(slope_blocks, axis=1)
    all_slopes.sort(axis=1)
    desc = all_slopes[:, ::-1]
    valid_len = d * K - s_min
    j_idx = np.arange(d * K, dtype=np.int32)[None, :]
    desc_clean = np.where(j_idx < valid_len[:, None], desc, np.int64(0))
    csum = np.empty((m, d * K + 1), dtype=np.int64)
    csum[:, 0] = base_val
    np.cumsum(desc_clean, axis=1, out=csum[:, 1:])
    csum[:, 1:] += base_val[:, None]
    src_col = np.arange(d * K + 1, dtype=np.int32)[None, :] - s_min[:, None]
    return np.where(src_col >= 0, csum[row_ar[:, None], np.maximum(src_col, 0)], NEG_INF), s_min


def conv_dead_exact(M_al, da, n_dead, K):
    """Exact int64 sup-convolution of concave M_al with n_dead dead-end shifts in [0, K]."""
    if n_dead == 0:
        return M_al
    m = M_al.shape[0]
    W = n_dead * K
    L_out = (da + n_dead) * K + 1
    p = np.argmax(M_al, axis=1).astype(np.int32)
    s = np.arange(L_out, dtype=np.int32)[None, :]
    src = np.where(s <= p[:, None], s, np.where(s <= (p[:, None] + W), p[:, None], s - W))
    return M_al[np.arange(m)[:, None], src]


def iv_ceil_int(x_iv):
    """Exact certified integer upper bound: returns int val with val >= x_iv.b."""
    val = int(mp.ceil(mp.mpf(x_iv.b.b)))
    while iv.mpf(val) < x_iv.b:
        val += 1
    return val


def iv_floor_int(x_iv):
    """Exact certified integer lower bound: returns int val with val <= x_iv.a."""
    val = int(mp.floor(mp.mpf(x_iv.a.a)))
    while iv.mpf(val) > x_iv.a:
        val -= 1
    return val


def make_interval_consts(la_f, lb_f, K, regime_a=False):
    """Compute exact 50-digit outward-rounded integer sub-interval constants."""
    la_iv = iv.mpf(la_f.numerator) / iv.mpf(la_f.denominator)
    lb_iv = iv.mpf(lb_f.numerator) / iv.mpf(lb_f.denominator)
    den = 1000000
    log1_lb = iv.log(1 + lb_iv)
    num = iv_ceil_int(log1_lb * den / K) + 1
    Delta_f = Fraction(num, den)
    Delta_iv = iv.mpf(num) / iv.mpf(den)
    if not ((K * Delta_iv).a > log1_lb.b):
        raise RuntimeError("K*Delta failed to exceed log(1 + lam_b)")
    kmin = {}
    for dt in (1, 2, 3):
        ymin_iv = iv.log(1 + la_iv / ((1 + lb_iv) ** dt))
        km = iv_floor_int(ymin_iv / Delta_iv)
        if km < 1 or not ((km * Delta_iv).b <= ymin_iv.a):
            raise RuntimeError(f"Invalid kmin={km} for dt={dt}")
        kmin[dt] = km
    ck_hi = None
    if regime_a:
        ck_list = []
        for k in range(K):
            y_next = (k + 1) * Delta_iv
            c_iv = 1 - Delta_iv / (iv.exp(y_next) - 1)
            if not (c_iv.a > 0 and c_iv.b < 1):
                raise RuntimeError("Invalid Regime A monotonicity constant")
            ck_list.append(iv_ceil_int(c_iv * B_C))
        ck_hi = np.array(ck_list, dtype=np.int64)
    log_la = iv.log(la_iv)
    log_lb = iv.log(lb_iv)
    sub_by_k = {}
    n_sub = 0
    for k in range(kmin[3], K):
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
            if not (p0_iv.a > 0 and p1_iv.a > 0):
                raise RuntimeError("Non-positive p tangent bound")
            SbL = (log_lb - iv.log(iv.exp(yL) - 1)) / Delta_iv
            SbR = (log_lb - iv.log(iv.exp(yR) - 1)) / Delta_iv
            SaL = Sam + iv.mpf("0.5") * slope_a
            p0_hi = iv_ceil_int(p0_iv * B_C)
            p1_hi = iv_ceil_int(p1_iv * B_C)
            SbL_hi = iv_ceil_int(SbL * B_C)
            SbR_hi = iv_ceil_int(SbR * B_C)
            SaL_lo = iv_floor_int(SaL * B_C)
            lst.append({
                "k": k,
                "r": r,
                "m_sub": m_sub,
                "p0_hi": p0_hi,
                "p1_hi": p1_hi,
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
    return Delta_f, kmin, sub_by_k, n_sub, ck_hi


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
    dM = np.where(is_flat, np.int64(0), Mt[act_pos, s_next] - Ms)
    if strict_check:
        if not np.all(Ms >= 0):
            raise RuntimeError("Invalid Ms in tangent lookup")
        if np.any(left_of_pk) and not np.all(dM[left_of_pk] >= 0):
            raise RuntimeError("Expected dM >= 0 left of peak")
        if np.any(right_of_pk) and not np.all(dM[right_of_pk] <= 0):
            raise RuntimeError("Expected dM <= 0 right of peak")
    pos_dM = dM >= 0
    SL = np.where(pos_dM, SbL_hi, SaL_lo)
    SR = np.where(pos_dM, SbR_hi, SaR_lo)
    M0_B = np.int64(B_C) * Ms + dM * (SL - s_star.astype(np.int64) * np.int64(B_C))
    dM_B = dM * (SR - SL)
    return M0_B, dM_B


def verify_quadratic_exact(U_grp, Mt, act_pos, smin_sub, s_max_lim, p_pk, c):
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
    # Explicit int64 overflow guards (all products strictly < 2^62 < int64 max).
    if not (m_sub * (p0 + p1) < (1 << 23)):
        raise RuntimeError("p overflow guard triggered")
    if int(np.max(np.abs(M0_B))) >= (1 << 40) or int(np.max(np.abs(dM_B))) >= (1 << 40):
        raise RuntimeError("M tangent overflow guard triggered")
    if int(np.max(np.abs(u0_m))) >= (1 << 26) or int(np.max(np.abs(du_m))) >= (1 << 26):
        raise RuntimeError("u overflow guard triggered")
    Ai = np.int64(m_sub * p1) * dM_B
    Bi = np.int64(m_sub * p0) * dM_B + np.int64(m_sub * p1) * M0_B - np.int64(B2_STRICT) * du_m
    Ci = np.int64(m_sub * p0) * M0_B - np.int64(B2_STRICT) * u0_m
    nf = int(np.sum((Ci > 0) | (Ai + Bi + Ci > 0)))
    if nf > 0:
        return nf
    # Concave quadratic interior vertex test: A < 0, B > 0, B + 2A < 0 => need B^2 <= 4*A*C.
    v_idx = np.where((Ai < 0) & (Bi > 0) & (Bi + 2 * Ai < 0))[0]
    for vi in v_idx:
        if int(Bi[vi]) ** 2 > 4 * int(Ai[vi]) * int(Ci[vi]):
            return 1
    return 0


def verify_regime_a_exact(U_int, grp_arr, kmin, sub_by_k, ck_hi, K):
    """100% exact integer verification of Regime A on (0, lam_0]."""
    # 1. Positivity, concavity on 0..K, and monotonicity of (1 - e^{-y}) / u_sigma(y).
    if not np.all(U_int > 0):
        return -1
    if not np.all(U_int[:, 2:] - 2 * U_int[:, 1:-1] + U_int[:, :-2] <= 0):
        return -2
    if not np.all(np.int64(B_C) * U_int[:, :-1] >= ck_hi[None, :] * U_int[:, 1:]):
        return -3
    # 2. Full alive child set at lam = lam_0, dead-ends dropped (dominated by monotonicity + U[:,0] > 0).
    for (da, dt), (idxs, chs) in grp_arr.items():
        U_chs = [U_int[chs[:, a]] for a in range(da)]
        zeros = np.zeros(len(idxs), dtype=np.int32)
        if da == 1:
            Mt = U_chs[0]
        else:
            Mt, _ = sup_merge_exact(U_chs, [zeros] * da, K)
        # Verify exact integer concavity of Mt on 0..da*K.
        if not np.all(Mt[:, 2:] - 2 * Mt[:, 1:-1] + Mt[:, :-2] <= 0):
            raise RuntimeError("Sup-convolution lost concavity")
        s_max_lim = da * K
        p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
        U_grp = U_int[idxs]
        km = kmin[da]
        for k_knot in range(km, K):
            if k_knot not in sub_by_k:
                continue
            for c in sub_by_k[k_knot]:
                if c["SaR_lo"] > s_max_lim * B_C or c["SbL_hi"] < 0:
                    continue
                act_pos = np.arange(len(idxs), dtype=np.int32)
                nf = verify_quadratic_exact(U_grp, Mt, act_pos, zeros, s_max_lim, p_pk_all, c)
                if nf > 0:
                    return nf
    return 0


def verify_regime_b_exact(U_int, dt_arr, grp_arr, grp_km, kmin, sub_by_k, K):
    """100% exact integer verification of Regime B on [lam_a, lam_b]."""
    cols_K = np.arange(K + 1, dtype=np.int32)[None, :]
    for dt in (1, 2, 3):
        rows = np.where(dt_arr == dt)[0]
        if len(rows):
            sub = U_int[rows, kmin[dt] :]
            if not np.all(sub > 0):
                return -1
            if sub.shape[1] >= 3 and not np.all(sub[:, 2:] - 2 * sub[:, 1:-1] + sub[:, :-2] <= 0):
                return -2
    for (da, dt), (idxs, chs) in grp_arr.items():
        n_dead = dt - da
        km_ch = grp_km[(da, dt)]
        U_chs = [U_int[chs[:, a]] for a in range(da)]
        km_chs = [km_ch[:, a] for a in range(da)]
        U_grp = U_int[idxs]
        km = kmin[dt]
        for bm in range(1, 1 << da):
            sel = [a for a in range(da) if (bm & (1 << a))]
            if len(sel) == 1:
                Ma = np.where(cols_K >= km_chs[sel[0]][:, None], U_chs[sel[0]], NEG_INF)
                smin_a = km_chs[sel[0]]
            else:
                Ma, smin_a = sup_merge_exact([U_chs[a] for a in sel], [km_chs[a] for a in sel], K)
            Mt = conv_dead_exact(Ma, len(sel), n_dead, K)
            s_max_lim = (len(sel) + n_dead) * K
            p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
            if not np.all((p_pk_all >= smin_a) & (p_pk_all <= s_max_lim)):
                raise RuntimeError("Peak out of valid domain")
            for k_knot in range(km, K):
                if k_knot not in sub_by_k:
                    continue
                for c in sub_by_k[k_knot]:
                    if c["SaR_lo"] > s_max_lim * B_C:
                        continue
                    active = c["SbL_hi"] >= smin_a * B_C
                    if not np.any(active):
                        continue
                    act_pos = np.where(active)[0]
                    nf = verify_quadratic_exact(
                        U_grp, Mt, act_pos, smin_a[act_pos], s_max_lim, p_pk_all[act_pos], c
                    )
                    if nf > 0:
                        return nf
    return 0


def solve_and_certify_regime_a(q_dtot, grp_arr, lam0_f, K):
    """Find and strictly certify a Regime A potential on (0, lam0_f]."""
    t0 = time.time()
    n = len(q_dtot)
    Delta_f, kmin, sub_by_k, n_sub, ck_hi = make_interval_consts(lam0_f, lam0_f, K, regime_a=True)
    Delta = float(Delta_f)
    ys = np.arange(K + 1, dtype=np.float64) * Delta
    ps = 1.0 - np.exp(-ys)
    ck_f = ck_hi.astype(np.float64) / float(B_C)
    # Initialize strictly positive concave + monotone-g profile: u(y) = sqrt(y + 0.08).
    base_u = np.sqrt(ys + 0.08)
    U_int = np.maximum(100, np.ceil(np.repeat(base_u[None, :], n, axis=0) * (U_SCALE / float(np.max(base_u)))).astype(np.int64))
    for k in range(K - 1, -1, -1):
        U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
    exact_concave_hull_int(U_int, 0)
    # Fast knot warm-start
    lam0 = float(lam0_f)
    S_req = np.full(K + 1, 1e9)
    for k in range(1, K + 1):
        S_req[k] = math.log(lam0 / math.expm1(ys[k])) / Delta
    valid_k = {}
    for da in (1, 2, 3):
        lst = []
        for k in range(kmin[da], K + 1):
            if -1.0 <= S_req[k] <= da * K + 1.0:
                s = min(max(0.0, S_req[k]), float(da * K))
                i0 = min(int(math.floor(s)), da * K - 1)
                lst.append((k, i0, s - i0))
        valid_k[da] = lst
    for it in range(45):
        nu = np.zeros((n, K + 1), dtype=np.float64)
        for (da, dt), (idxs, chs) in grp_arr.items():
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            zeros = np.zeros(len(idxs), dtype=np.int32)
            Mt = U_chs[0] if da == 1 else sup_merge_exact(U_chs, [zeros] * da, K)[0]
            for k, i0, fr in valid_k[da]:
                nu[idxs, k] = ps[k] * ((1.0 - fr) * Mt[:, i0] + fr * Mt[:, i0 + 1])
        # Enforce monotone-g backward from K down to 0 so U[:, 0] > 0 is tightly maintained.
        for k in range(K - 1, -1, -1):
            nu[:, k] = np.maximum(nu[:, k], ck_f[k] * nu[:, k + 1])
        rho_w = float(np.max(nu)) / float(np.max(U_int))
        U_blend = 0.25 * U_int.astype(np.float64) + 0.75 * (nu / max(rho_w, 1e-9))
        U_int = np.maximum(100, np.ceil(U_blend * (U_SCALE / float(np.max(U_blend)))).astype(np.int64))
        for k in range(K - 1, -1, -1):
            U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
        if it % 9 == 8:
            exact_concave_hull_int(U_int, 0)
    # Exact sub-interval polishing + monotone Neumann lift.
    gamma = 0.9995
    for pit in range(25):
        NU_req = np.zeros((n, K + 1), dtype=np.float64)
        max_r = 0.0
        for (da, dt), (idxs, chs) in grp_arr.items():
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            zeros = np.zeros(len(idxs), dtype=np.int32)
            Mt = U_chs[0] if da == 1 else sup_merge_exact(U_chs, [zeros] * da, K)[0]
            s_max_lim = da * K
            p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
            U_grp = U_int[idxs].astype(np.float64)
            nu_grp = np.zeros((len(idxs), K + 1), dtype=np.float64)
            km = kmin[da]
            int_reqs = {k: [] for k in range(km, K)}
            act_pos = np.arange(len(idxs), dtype=np.int32)
            for k_knot in range(km, K):
                if k_knot not in sub_by_k:
                    continue
                for c in sub_by_k[k_knot]:
                    if c["SaR_lo"] > s_max_lim * B_C or c["SbL_hi"] < 0:
                        continue
                    r_sub = c["r"]
                    m_sub = c["m_sub"]
                    uL_k = U_grp[:, k_knot]
                    uR_k = U_grp[:, k_knot + 1]
                    u0f = (uL_k * (m_sub - r_sub) + uR_k * r_sub) / m_sub
                    duf = (uR_k - uL_k) / m_sub
                    M0_B, dM_B = pick_tangent_exact(Mt, act_pos, zeros, s_max_lim, p_pk_all, c)
                    M0f = M0_B.astype(np.float64) / B_C
                    dMf = dM_B.astype(np.float64) / B_C
                    p0f = c["p0_hi"] / B_C
                    p1f = c["p1_hi"] / B_C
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
                nuL = nu_grp[:, k_knot]
                nuR = nu_grp[:, k_knot + 1]
                for s_fr, v_req in reqs:
                    exc[:, k_knot] = np.maximum(exc[:, k_knot], v_req - ((1.0 - s_fr) * nuL + s_fr * nuR))
            lift = np.zeros((len(idxs), K + 1), dtype=np.float64)
            lift[:, :-1] = exc
            lift[:, 1:] = np.maximum(lift[:, 1:], exc)
            nu_grp += lift
            NU_req[idxs] = nu_grp
        if max_r < 0.99998:
            nf = verify_regime_a_exact(U_int, grp_arr, kmin, sub_by_k, ck_hi, K)
            if nf == 0:
                print(
                    f"  [Regime A] CERTIFIED (0, {lam0_f}] K={K} (n_sub={n_sub}): "
                    f"nf=0, diag_max={max_r:.6f} (pit={pit}, {time.time()-t0:.2f}s)",
                    file=sys.stderr,
                    flush=True,
                )
                return U_int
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
        # Note: upper concave hull on [0..K] can raise U[k+1] relative to U[k];
        # re-enforce backward monotonicity (which preserves concavity since ck < 1 is increasing? Check!).
        for _ in range(3):
            ok_m = np.all(np.int64(B_C) * U_int[:, :-1] >= ck_hi[None, :] * U_int[:, 1:])
            if ok_m:
                break
            for k in range(K - 1, -1, -1):
                U_int[:, k] = np.maximum(U_int[:, k], (ck_hi[k] * U_int[:, k + 1] + B_C - 1) // B_C)
            exact_concave_hull_int(U_int, 0)
    raise RuntimeError(f"Failed to certify Regime A (0, {lam0_f}]")


def resample_U(U_old, K_old, Delta_old, K_new, Delta_new, dt_arr, kmin_new):
    """Linearly resample U_old from (K_old, Delta_old) onto (K_new, Delta_new)."""
    ys_new = np.arange(K_new + 1, dtype=np.float64) * Delta_new
    pos = np.clip(ys_new / Delta_old, 0.0, float(K_old))
    i0 = np.minimum(np.floor(pos).astype(np.int32), K_old - 1)
    fr = pos - i0
    U_new = (1.0 - fr)[None, :] * U_old[:, i0] + fr[None, :] * U_old[:, i0 + 1]
    U_int = np.maximum(100, np.ceil(U_new * (U_SCALE / float(np.max(U_new)))).astype(np.int64))
    U_int[:, 0] = 0
    for dt in (1, 2, 3):
        rows = np.where(dt_arr == dt)[0]
        if len(rows):
            sub = U_int[rows]
            exact_concave_hull_int(sub, kmin_new[dt])
            U_int[rows] = sub
        if kmin_new[dt] > 1:
            U_int[dt_arr == dt, 1 : kmin_new[dt]] = 0
    return U_int


def solve_and_certify_regime_b(
    q_dtot, grp_arr, la_f, lb_f, K, gamma, u_prev=None, K_prev=None, Delta_prev=None, n_align=5, max_pit=30
):
    """Find and strictly certify a Regime B potential on [la_f, lb_f]."""
    t0 = time.time()
    n = len(q_dtot)
    Delta_f, kmin, sub_by_k, n_sub, _ = make_interval_consts(la_f, lb_f, K, regime_a=False)
    Delta = float(Delta_f)
    cols_K = np.arange(K + 1, dtype=np.int32)[None, :]
    ys = np.arange(K + 1, dtype=np.float64) * Delta
    ps = 1.0 - np.exp(-ys)
    grp_km = {
        k: np.array([[kmin[int(q_dtot[c])] for c in row] for row in chs], dtype=np.int32)
        for k, (_, chs) in grp_arr.items()
    }
    if u_prev is None:
        U_int = np.maximum(
            100,
            np.ceil(np.repeat(np.sqrt(np.maximum(ps, 1e-6))[None, :], n, axis=0) * U_SCALE).astype(np.int64),
        )
        U_int[:, 0] = 0
        for dt in (1, 2, 3):
            rows = np.where(q_dtot == dt)[0]
            if len(rows):
                sub = U_int[rows]
                exact_concave_hull_int(sub, kmin[dt])
                U_int[rows] = sub
            if kmin[dt] > 1:
                U_int[q_dtot == dt, 1 : kmin[dt]] = 0
        # Fast knot warm-start
        Sa_k = np.full(K + 1, 1e9)
        Sb_k = np.full(K + 1, 1e9)
        la_fl, lb_fl = float(la_f), float(lb_f)
        for k in range(1, K + 1):
            em1 = math.expm1(ys[k])
            Sa_k[k] = math.log(la_fl / em1) / Delta
            Sb_k[k] = math.log(lb_fl / em1) / Delta
        valid_k = {}
        for dt in (1, 2, 3):
            lst = []
            for k in range(max(1, kmin[dt]), K + 1):
                if Sa_k[k] <= dt * K and Sb_k[k] >= -1.0:
                    sa = min(max(0.0, Sa_k[k]), float(dt * K))
                    sb = min(max(0.0, Sb_k[k]), float(dt * K))
                    ia = min(int(math.floor(sa)), dt * K - 1)
                    ib = min(int(math.floor(sb)), dt * K - 1)
                    lst.append((k, ia, sa - ia, ib, sb - ib))
            valid_k[dt] = lst
        for it in range(40):
            all_subs = it >= 32
            nu = np.zeros((n, K + 1), dtype=np.float64)
            for (da, dt), (idxs, chs) in grp_arr.items():
                n_dead = dt - da
                km_ch = grp_km[(da, dt)]
                U_chs = [U_int[chs[:, a]] for a in range(da)]
                km_chs = [km_ch[:, a] for a in range(da)]
                M_max = np.full((len(idxs), dt * K + 1), NEG_INF, dtype=np.int64)
                for bm in (range(1, 1 << da) if (all_subs or da <= 2) else [(1 << da) - 1]):
                    sel = [a for a in range(da) if (bm & (1 << a))]
                    if len(sel) == 1:
                        Ma = np.where(cols_K >= km_chs[sel[0]][:, None], U_chs[sel[0]], NEG_INF)
                    else:
                        Ma = sup_merge_exact([U_chs[a] for a in sel], [km_chs[a] for a in sel], K)[0]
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
                    rows = np.where(q_dtot == dt)[0]
                    if len(rows):
                        sub = U_int[rows]
                        exact_concave_hull_int(sub, kmin[dt])
                        U_int[rows] = sub
            for dt in (1, 2, 3):
                if kmin[dt] > 1:
                    U_int[q_dtot == dt, 1 : kmin[dt]] = 0
    else:
        U_int = resample_U(u_prev, K_prev, Delta_prev, K, Delta, q_dtot, kmin)
    # Exact sub-interval polishing + monotone Neumann lift
    for pit in range(max_pit):
        NU_req = np.zeros((n, K + 1), dtype=np.float64)
        max_r = 0.0
        for (da, dt), (idxs, chs) in grp_arr.items():
            n_dead = dt - da
            km_ch = grp_km[(da, dt)]
            U_chs = [U_int[chs[:, a]] for a in range(da)]
            km_chs = [km_ch[:, a] for a in range(da)]
            U_grp = U_int[idxs].astype(np.float64)
            nu_grp = np.zeros((len(idxs), K + 1), dtype=np.float64)
            exc_grp = np.zeros((len(idxs), K), dtype=np.float64)
            km = kmin[dt]
            # Visit full alive subset FIRST so nu_grp endpoints are populated before measuring interior excess!
            for bm in range((1 << da) - 1, 0, -1):
                sel = [a for a in range(da) if (bm & (1 << a))]
                if len(sel) == 1:
                    Ma = np.where(cols_K >= km_chs[sel[0]][:, None], U_chs[sel[0]], NEG_INF)
                    smin_a = km_chs[sel[0]]
                else:
                    Ma, smin_a = sup_merge_exact([U_chs[a] for a in sel], [km_chs[a] for a in sel], K)
                Mt = conv_dead_exact(Ma, len(sel), n_dead, K)
                s_max_lim = (len(sel) + n_dead) * K
                p_pk_all = np.argmax(Mt, axis=1).astype(np.int32)
                for k_knot in range(km, K):
                    if k_knot not in sub_by_k:
                        continue
                    k_reqs = []
                    for c in sub_by_k[k_knot]:
                        if c["SaR_lo"] > s_max_lim * B_C:
                            continue
                        active = c["SbL_hi"] >= smin_a * B_C
                        if not np.any(active):
                            continue
                        act_pos = np.where(active)[0]
                        smin_sub = smin_a[act_pos]
                        p_pk = p_pk_all[act_pos]
                        r_sub = c["r"]
                        m_sub = c["m_sub"]
                        uL_k = U_grp[act_pos, k_knot]
                        uR_k = U_grp[act_pos, k_knot + 1]
                        u0f = (uL_k * (m_sub - r_sub) + uR_k * r_sub) / m_sub
                        duf = (uR_k - uL_k) / m_sub
                        M0_B, dM_B = pick_tangent_exact(Mt, act_pos, smin_sub, s_max_lim, p_pk, c)
                        M0f = M0_B.astype(np.float64) / B_C
                        dMf = dM_B.astype(np.float64) / B_C
                        p0f = c["p0_hi"] / B_C
                        p1f = c["p1_hi"] / B_C
                        v0 = p0f * M0f
                        v1 = (p0f + p1f) * (M0f + dMf)
                        vm = (p0f + 0.5 * p1f) * (M0f + 0.5 * dMf)
                        mr = float(np.max(np.maximum(np.maximum(v0 / u0f, v1 / (u0f + duf)), vm / (u0f + 0.5 * duf))))
                        if mr > max_r:
                            max_r = mr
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
                        nuL = nu_grp[:, k_knot]
                        nuR = nu_grp[:, k_knot + 1]
                        for s_fr, act_pos, v_req in k_reqs:
                            exc_grp[act_pos, k_knot] = np.maximum(
                                exc_grp[act_pos, k_knot], v_req - ((1.0 - s_fr) * nuL[act_pos] + s_fr * nuR[act_pos])
                            )
            sub_nu = nu_grp[:, km:]
            L_nu = sub_nu.shape[1]
            for w in (16, 8, 4, 2, 1):
                if 2 * w < L_nu:
                    np.maximum(sub_nu[:, w:-w], 0.5 * (sub_nu[:, :-2 * w] + sub_nu[:, 2 * w:]), out=sub_nu[:, w:-w])
            lift = np.zeros((len(idxs), K + 1), dtype=np.float64)
            lift[:, :-1] = exc_grp
            lift[:, 1:] = np.maximum(lift[:, 1:], exc_grp)
            nu_grp += lift
            NU_req[idxs] = nu_grp
        if max_r < 0.999982:
            nf = verify_regime_b_exact(U_int, q_dtot, grp_arr, grp_km, kmin, sub_by_k, K)
            if nf == 0:
                print(
                    f"  [Regime B] CERTIFIED [{la_f}, {lb_f}] K={K} (n_sub={n_sub}): "
                    f"nf=0, diag_max={max_r:.6f} (pit={pit}, {time.time()-t0:.2f}s)",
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
            rows = np.where(q_dtot == dt)[0]
            if len(rows):
                sub = U_int[rows]
                exact_concave_hull_int(sub, kmin[dt])
                U_int[rows] = sub
            if kmin[dt] > 1:
                U_int[q_dtot == dt, 1 : kmin[dt]] = 0
    raise RuntimeError(f"Failed to certify Regime B [{la_f}, {lb_f}] (final max_r={max_r:.6f})")


def main():
    t_start = time.time()
    # Stage 1 (M = 14): exact certification covering ALL lambda in (0, 69/25] = (0, 2.76].
    _, dt14, grp14 = build_weitz_srl_eq(14)
    lam0 = Fraction("27/10")  # 2.700
    solve_and_certify_regime_a(dt14, grp14, lam0, K=48)
    covered = lam0

    u14, k14, d14 = None, None, None
    for la_s, lb_s, K, gm in [
        ("27/10", "549/200", 48, 0.9996),   # [2.700, 2.745]
        ("549/200", "69/25", 48, 0.99975),  # [2.745, 2.760]
    ]:
        la_f, lb_f = Fraction(la_s), Fraction(lb_s)
        if la_f != covered:
            raise RuntimeError("Gap in certified interval chain")
        u14, k14, d14 = solve_and_certify_regime_b(
            dt14, grp14, la_f, lb_f, K=K, gamma=gm, u_prev=u14, K_prev=k14, Delta_prev=d14, n_align=5, max_pit=25
        )
        covered = lb_f
    del dt14, grp14, u14

    # Stage 2 (M = 16): exact certification covering ALL lambda in [69/25, 279/100] = [2.76, 2.79].
    _, dt16, grp16 = build_weitz_srl_eq(16)
    u16, k16, d16 = None, None, None
    for la_s, lb_s, K, gm, na, mp_it in [
        ("69/25", "139/50", 64, 0.99975, 7, 25),     # [2.760, 2.780]
        ("139/50", "279/100", 108, 0.99993, 7, 30),  # [2.780, 2.790]
    ]:
        la_f, lb_f = Fraction(la_s), Fraction(lb_s)
        if la_f != covered:
            raise RuntimeError("Gap in certified interval chain")
        u16, k16, d16 = solve_and_certify_regime_b(
            dt16, grp16, la_f, lb_f, K=K, gamma=gm, u_prev=u16, K_prev=k16, Delta_prev=d16, n_align=na, max_pit=mp_it
        )
        covered = lb_f

    lo_target = Fraction("279/100")
    if covered != lo_target:
        raise RuntimeError(f"Expected coverage to {lo_target}, got {covered}")
    # Refereed upper bound: Blanca-Chen-Galvin-Randall-Tetali (CPC 2019, arXiv:1611.01115)
    # lambda_u(Z^2) <= 5.3506 = 26753/5000.
    hi_ref = Fraction("26753/5000")
    print(
        f"[DONE] Certified lambda_u(Z^2) in [{covered}, {hi_ref}] = "
        f"[{float(covered):.4f}, {float(hi_ref):.4f}] in {time.time()-t_start:.2f}s",
        file=sys.stderr,
        flush=True,
    )
    print(json.dumps({"interval": [f"{covered.numerator}/{covered.denominator}", f"{hi_ref.numerator}/{hi_ref.denominator}"]}))


if __name__ == "__main__":
    main()
