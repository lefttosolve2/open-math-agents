#!/usr/bin/env python3
"""Lower bound for the square-lattice self-avoiding walk connective constant.

Based on laurilehtinen's bridge verifier (Left to Solve PR 241933) via
rough93 (PR 250383, commit 45d68079c794ac28276a706ac5052faa452c4c0a).
The inherited zero-, one- and two-strand small-strip calculation and
local row rules are credited to those contributions. See README.md.

Changes by bjquinn with OpenAI Codex, December 2026
* Group the three-port transfer by exterior occupation and endpoint status.
* Evaluate widths one through eight by a common phase-indexed sweep.
* Renew the sum of all long right halves in one vector and use a wider
  first-contact window. Only a finite number of nonnegative iterates is used.
"""
import json
import sys
import time
from fractions import Fraction
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np


# Target exact rational fugacity z = P_NUM / Q_DEN -> proves mu_2 >= Q_DEN / P_NUM!
# Upper bound: Couronne (J. Stat. Phys. 2025) = 2662343 / 1000000.
P_NUM = 10000
Q_DEN = 26319
UPPER_STR = "2662343/1000000"

W_MAX = 15
G_MAX = 60
S_BITS = 40
SCALE_INT = 1 << S_BITS
SCALE_F = float(SCALE_INT)

# IEEE-754 float64 unit roundoff u = 2^-53
EPS_U = 2.0 ** -53
SUBNORM_PAD = 1e-300


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ==============================================================================
# RIGOROUS NONNEGATIVE MATRIX ARITHMETIC (HIGHAM THEOREM 3.1)
# ==============================================================================

def mm_lo(A_lo, B_lo):
    """Rigorous entrywise lower bound on A @ B for nonnegative A >= A_lo >= 0, B >= B_lo >= 0."""
    d = A_lo.shape[1]
    assert d == B_lo.shape[0] and d < (1 << 25)
    # Higham Thm 3.1: fl(AB) <= (1 + gamma_d) AB => AB >= fl(AB) / (1 + gamma_d) >= fl(AB) * (1 - 2*d*u)
    factor = 1.0 - (2.0 * d + 12.0) * EPS_U
    raw = A_lo @ B_lo
    return np.maximum(0.0, raw * factor - SUBNORM_PAD)


def mm_hi(A_hi, B_hi):
    """Rigorous entrywise upper bound on A @ B for nonnegative 0 <= A <= A_hi, 0 <= B <= B_hi."""
    d = A_hi.shape[1]
    assert d == B_hi.shape[0] and d < (1 << 25)
    # Higham Thm 3.1: fl(AB) >= (1 - gamma_d) AB => AB <= fl(AB) / (1 - gamma_d) <= fl(AB) * (1 + 2*d*u)
    factor = 1.0 + (2.0 * d + 12.0) * EPS_U
    raw = A_hi @ B_hi
    return raw * factor + SUBNORM_PAD


def sum_lo(arr):
    """Rigorous lower bound on sum of nonnegative float64 array."""
    n = arr.size
    if n == 0:
        return 0.0
    factor = 1.0 - 2.0 * n * EPS_U
    return max(0.0, float(np.sum(arr)) * factor - SUBNORM_PAD)


def sum_hi(arr):
    """Rigorous upper bound on sum of nonnegative float64 array."""
    n = arr.size
    if n == 0:
        return 0.0
    factor = 1.0 + 2.0 * n * EPS_U
    return float(np.sum(arr)) * factor + SUBNORM_PAD


def dot_prod_lo(A_lo, B_lo):
    """Rigorous lower bound on sum(A * B) for nonnegative matrices."""
    return float(mm_lo(A_lo.reshape(1, -1), B_lo.reshape(-1, 1))[0, 0])


def dot_prod_hi(A_hi, B_hi):
    """Rigorous upper bound on sum(A * B) for nonnegative matrices."""
    return float(mm_hi(A_hi.reshape(1, -1), B_hi.reshape(-1, 1))[0, 0])


def add_lo(a, b):
    return np.maximum(0.0, (a + b) * (1.0 - 2.0 * EPS_U))


def add_hi(a, b):
    return (a + b) * (1.0 + 2.0 * EPS_U) + SUBNORM_PAD


def sub_lo(a_lo, b_hi):
    """Rigorous lower bound on a - b (clamped at 0 for known-nonnegative quantities)."""
    # Use nextafter downward on difference!
    d = a_lo - b_hi
    d = np.where(d > 0.0, np.nextafter(d, 0.0), 0.0)
    return d


def sub_hi(a_hi, b_lo):
    """Rigorous upper bound on a - b."""
    d = a_hi - b_lo
    return np.nextafter(d, np.inf)


def scalar_mul_lo(c_lo, M_lo):
    return np.maximum(0.0, (c_lo * M_lo) * (1.0 - 2.0 * EPS_U) - SUBNORM_PAD)


def scalar_mul_hi(c_hi, M_hi):
    return (c_hi * M_hi) * (1.0 + 2.0 * EPS_U) + SUBNORM_PAD


def z_interval(p, q):
    """Exact float64 enclosure [z_lo, z_hi] of rational p/q verified against Fraction."""
    zf = p / q
    z_lo = zf
    while Fraction(z_lo) > Fraction(p, q):
        z_lo = float(np.nextafter(z_lo, 0.0))
    z_hi = zf
    while Fraction(z_hi) < Fraction(p, q):
        z_hi = float(np.nextafter(z_hi, 1.0))
    assert Fraction(z_lo) <= Fraction(p, q) <= Fraction(z_hi)
    return z_lo, z_hi


def zpow_enclosures(p, q, max_k):
    """Exact float64 enclosures (zpow_lo, zpow_hi) for (p/q)^k, k = 0..max_k, via exact Fraction!"""
    plo = np.zeros(max_k + 1, dtype=np.float64)
    phi = np.zeros(max_k + 1, dtype=np.float64)
    cur = Fraction(1, 1)
    zq = Fraction(p, q)
    for k in range(max_k + 1):
        f = float(cur)
        fl = f
        while Fraction(fl) > cur:
            fl = float(np.nextafter(fl, 0.0))
        fh = f
        while Fraction(fh) < cur:
            fh = float(np.nextafter(fh, np.inf))
        plo[k] = fl
        phi[k] = fh
        cur *= zq
    return plo, phi


# ==============================================================================
# PART 1: ZERO-EXTERIOR-RAY MOTZKIN WORDS & CATALAN GLUING MATRICES
# ==============================================================================

def gen_words(L, n_open):
    """Strictly sorted np.int64 array of all length-L 2-bit balanced words with n_open '*'s (3)
    and non-enclosing balanced '1'='(', '2'=')'."""
    res = []

    def rec(pos, depth, op, acc):
        rem = pos + 1
        if depth > rem or op > rem - depth:
            return
        if pos == -1:
            if depth == 0 and op == 0:
                res.append(acc)
            return
        sh = 2 * pos
        rec(pos - 1, depth, op, acc)
        if depth > 0:
            rec(pos - 1, depth - 1, op, acc | (1 << sh))
        if depth + 1 <= rem - 1:
            rec(pos - 1, depth + 1, op, acc | (2 << sh))
        if depth == 0 and op > 0:
            rec(pos - 1, 0, op - 1, acc | (3 << sh))

    rec(L - 1, 0, n_open, 0)
    return np.array(res, dtype=np.int64)


def find_partner_vec(words, pos, direction, L):
    n = len(words)
    partner = np.full(n, -1, dtype=np.int32)
    depth = np.ones(n, dtype=np.int32)
    active = np.ones(n, dtype=bool)
    p = pos + direction
    inc_val = 1 if direction == 1 else 2
    dec_val = 2 if direction == 1 else 1
    while 0 <= p < L:
        if not np.any(active):
            break
        d = (words[active] >> (2 * p)) & 3
        delta = np.where(d == inc_val, 1, np.where(d == dec_val, -1, 0))
        idx = np.flatnonzero(active)
        depth[idx] += delta
        hit = idx[depth[idx] == 0]
        if len(hit):
            partner[hit] = p
            active[hit] = False
        p += direction
    assert np.all(partner >= 0)
    return partner


def mirror_words(words, w):
    out = np.zeros_like(words)
    swap = np.array([0, 2, 1, 3], dtype=np.int64)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        out |= swap[d] << (2 * (w - 1 - i))
    return out


def compress_occ(words, w):
    mask = np.zeros(len(words), dtype=np.int32)
    pat = np.zeros(len(words), dtype=np.int64)
    cnt = np.zeros(len(words), dtype=np.int32)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        occ = (d != 0)
        mask |= occ.astype(np.int32) << i
        pat |= np.where(occ, d << (2 * cnt), np.int64(0))
        cnt += occ.astype(np.int32)
    return mask, pat, cnt


def build_all_gluing_matrices(max_k):
    """Build exact 0/1 Catalan gluing matrices:
      G1[k] (V_1 x V_1 on 2k+1 slots -> single L-R path)
      G0[k] (V_0 x V_0 on 2k slots, k>=1 -> single Hamiltonian cycle)
      G2[k] (V_2 x V_0 on 2k+2 slots -> single path joining the 2 '*'s)"""
    G1, P1 = {}, {}
    for k in range(max_k + 1):
        m_len = 2 * k + 1
        pats = []
        def r1(pos, depth, op, acc):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0: return
            if pos == -1:
                if depth == 0 and op == 0: pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0: r1(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1: r1(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0: r1(pos - 1, 0, op - 1, acc | (3 << sh))
        r1(m_len - 1, 0, 1, 0)
        pats = np.array(pats, dtype=np.int64)
        ms, ops = [], []
        for wd in pats:
            pr = [-1] * m_len; st = []; o = -1
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1: st.append(i)
                elif d == 2: j = st.pop(); pr[i] = j; pr[j] = i
                elif d == 3: o = i
            ms.append(pr); ops.append(o)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1, o1 = ms[i], ops[i]
            for j in range(n):
                m2, o2 = ms[j], ops[j]
                cur = o1; cnt = 1; turn = 0
                while True:
                    nxt = m2[cur] if turn == 0 else m1[cur]
                    if nxt == -1: break
                    cur = nxt; cnt += 1; turn ^= 1
                if cnt == m_len and cur == o2:
                    mat[i, j] = 1.0
        G1[k], P1[k] = mat, pats

    G0, P0 = {}, {}
    for k in range(1, max_k + 1):
        m_len = 2 * k
        pats = []
        def r0(pos, depth, acc):
            rem = pos + 1
            if depth > rem or (rem - depth) % 2 != 0: return
            if pos == -1:
                if depth == 0: pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0: r0(pos - 1, depth - 1, acc | (1 << sh))
            if depth + 1 <= rem - 1: r0(pos - 1, depth + 1, acc | (2 << sh))
        r0(m_len - 1, 0, 0)
        pats = np.array(pats, dtype=np.int64)
        ms = []
        for wd in pats:
            pr = [-1] * m_len; st = []
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1: st.append(i)
                elif d == 2: j = st.pop(); pr[i] = j; pr[j] = i
            ms.append(pr)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1 = ms[i]
            for j in range(n):
                m2 = ms[j]
                cur = 0; cnt = 0; turn = 0
                while True:
                    cur = m1[cur] if turn == 0 else m2[cur]
                    cnt += 1; turn ^= 1
                    if cur == 0: break
                if cnt == m_len:
                    mat[i, j] = 1.0
        G0[k], P0[k] = mat, pats

    G2, P2_v2, P2_v0 = {}, {}, {}
    for k in range(max_k):
        m_len = 2 * k + 2
        p0 = P0[k + 1]
        p2 = []
        def r2(pos, depth, op, acc):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0: return
            if pos == -1:
                if depth == 0 and op == 0: p2.append(acc)
                return
            sh = 2 * pos
            if depth > 0: r2(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1: r2(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0: r2(pos - 1, 0, op - 1, acc | (3 << sh))
        r2(m_len - 1, 0, 2, 0)
        p2 = np.array(p2, dtype=np.int64)
        def to_m(pats_arr):
            ms, ops = [], []
            for wd in pats_arr:
                pr = [-1] * m_len; st = []; o = []
                for i in range(m_len):
                    d = (int(wd) >> (2 * i)) & 3
                    if d == 1: st.append(i)
                    elif d == 2: j = st.pop(); pr[i] = j; pr[j] = i
                    elif d == 3: o.append(i)
                ms.append(pr); ops.append(o)
            return ms, ops
        m0, _ = to_m(p0); m2, o2 = to_m(p2)
        mat = np.zeros((len(p2), len(p0)), dtype=np.float64)
        for i in range(len(p2)):
            a, b = o2[i]
            for j in range(len(p0)):
                cur = a; cnt = 1; turn = 0
                while True:
                    nxt = m0[j][cur] if turn == 0 else m2[i][cur]
                    if nxt == -1: break
                    cur = nxt; cnt += 1; turn ^= 1
                if cnt == m_len and cur == b:
                    mat[i, j] = 1.0
        G2[k], P2_v2[k], P2_v0[k] = mat, p2, p0
    return G1, P1, G0, P0, G2, P2_v2, P2_v0


def build_col_ops(words, w, words0=None):
    """Precompute exact column transition index arrays for c = 0..w-1.
    If words0 is provided (for V_2), also returns (mrg_src, mrg_dst0) for (3,3) merges into V_0."""
    L = w + 1
    N = len(words)
    all_idx = np.arange(N, dtype=np.int32)
    ops = []
    for c in range(w):
        h = (words >> (2 * c)) & 3
        a = (words >> (2 * (c + 1))) & 3
        clr = ~((np.int64(3) << (2 * c)) | (np.int64(3) << (2 * (c + 1))))
        base = words & clr
        m0 = (h == 0) & (a == 0)
        stay = all_idx[m0]
        srcs, dsts = [], []

        def add_t(mask_or_idx, t_words):
            if len(t_words) == 0: return
            s = all_idx[mask_or_idx] if mask_or_idx.dtype == bool else mask_or_idx
            d = np.searchsorted(words, t_words).astype(np.int32)
            srcs.append(s); dsts.append(d)

        if c < w - 1 and np.any(m0):
            add_t(m0, base[m0] | (np.int64(1) << (2 * c)) | (np.int64(2) << (2 * (c + 1))))
        m1 = (h != 0) ^ (a != 0)
        if np.any(m1):
            tok = np.where(h[m1] != 0, h[m1], a[m1])
            b1 = base[m1]
            add_t(m1, b1 | (tok << (2 * c)))
            if c < w - 1:
                add_t(m1, b1 | (tok << (2 * (c + 1))))

        mrg_s = np.empty(0, np.int32); mrg_d0 = np.empty(0, np.int32)
        m2 = (h != 0) & (a != 0)
        if np.any(m2):
            idx2 = all_idx[m2]
            h2, a2, w2, b2 = h[m2], a[m2], words[m2], base[m2]
            s21 = (h2 == 2) & (a2 == 1)
            if np.any(s21): add_t(idx2[s21], b2[s21])
            s11 = (h2 == 1) & (a2 == 1)
            if np.any(s11):
                p = find_partner_vec(w2[s11], c + 1, +1, L)
                add_t(idx2[s11], (b2[s11] & ~(np.int64(3) << (2 * p))) | (np.int64(1) << (2 * p)))
            s22 = (h2 == 2) & (a2 == 2)
            if np.any(s22):
                p = find_partner_vec(w2[s22], c, -1, L)
                add_t(idx2[s22], (b2[s22] & ~(np.int64(3) << (2 * p))) | (np.int64(2) << (2 * p)))
            s31 = (h2 == 3) & (a2 == 1)
            if np.any(s31):
                p = find_partner_vec(w2[s31], c + 1, +1, L)
                add_t(idx2[s31], (b2[s31] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            s23 = (h2 == 2) & (a2 == 3)
            if np.any(s23):
                p = find_partner_vec(w2[s23], c, -1, L)
                add_t(idx2[s23], (b2[s23] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            if words0 is not None:
                s33 = (h2 == 3) & (a2 == 3)
                if np.any(s33):
                    mrg_s = idx2[s33]
                    mrg_d0 = np.searchsorted(words0, b2[s33]).astype(np.int32)

        z_src = np.concatenate(srcs) if srcs else np.empty(0, np.int32)
        z_dst = np.concatenate(dsts) if dsts else np.empty(0, np.int32)
        # Verify max in-degree <= 8 so sum of <=8 exact ints <= 2^48 is < 2^51 << 2^53!
        if len(z_dst):
            assert int(np.max(np.bincount(z_dst, minlength=N))) <= 8
        if words0 is not None:
            if len(mrg_d0):
                assert int(np.max(np.bincount(mrg_d0, minlength=len(words0)))) <= 8
            ops.append((stay, z_src, z_dst, mrg_s, mrg_d0))
        else:
            ops.append((stay, z_src, z_dst))
    return ops


# ==============================================================================
# BIT-EXACT SCALED INT64 TRANSFER PRIMITIVES (ZERO FLOATING-POINT ROUNDING)
# ==============================================================================


def scatter(dst,index,weights):
    """Bound every intermediate integer sum, including merges at a port."""
    if not len(weights):
        return
    flat = np.ravel_multi_index(index,dst.shape) if isinstance(index,tuple) else index
    fan = int(np.bincount(flat).max())
    assert int(dst.max()) + fan * int(weights.max()) < (1 << 62)
    np.add.at(dst,index,weights)


def bins_upper(index,weights,minlength):
    """Positive sums at a port or glue. Use the actual maximum fan-in."""
    fan = int(np.max(np.bincount(index),initial=0))
    assert fan < (1 << 25)
    a = np.bincount(index,weights=weights,minlength=minlength)
    return a * (1.0 + (2 * fan + 16) * EPS_U) + SUBNORM_PAD


def exact_bincount_mul(vec_int, z_src, z_dst, N, p, q, round_up):
    """Exact integer sum via bincount (guarded < 2^51 << 2^53) followed by exact int64 floor/ceil * p // q."""
    if len(z_src) == 0:
        return np.zeros(N, dtype=np.int64)
    mx = int(vec_int.max())
    if mx > (1 << 48):
        raise OverflowError(f"Exact-int bincount guard violated: max={mx}")
    s_i = np.bincount(z_dst, weights=vec_int[z_src].astype(np.float64), minlength=N).astype(np.int64)
    s_mx = int(s_i.max())
    if s_mx * p + q >= (1 << 62):
        raise OverflowError(f"int64 mul overflow guard violated: {s_mx} * {p}")
    add_r = (q - 1) if round_up else 0
    return (s_i * p + add_r) // q


def apply_col_range_int(vec, ops, N, c_start, c_end, p, q, round_up):
    for c in range(c_start, c_end):
        stay, z_src, z_dst = ops[c]
        nxt = exact_bincount_mul(vec, z_src, z_dst, N, p, q, round_up)
        nxt[stay] += vec[stay]
        vec = nxt
    return vec


def apply_row_int(cur_rb, sh_idx, rb_idx, ops, N, p, q, round_up):
    vec = np.zeros(N, dtype=np.int64)
    vec[sh_idx] = cur_rb
    vec = apply_col_range_int(vec, ops, N, 0, len(ops), p, q, round_up)
    return vec[rb_idx]


def pair_two_stars_to_v0(words2_arr, L):
    n = len(words2_arr)
    p_l = np.full(n, -1, dtype=np.int32)
    p_r = np.full(n, -1, dtype=np.int32)
    for i in range(L):
        is3 = ((words2_arr >> (2 * i)) & 3) == 3
        p_l[is3 & (p_l == -1)] = i
        p_r[is3] = i
    out = words2_arr & ~(np.int64(3) << (2 * p_l)) & ~(np.int64(3) << (2 * p_r))
    return out | (np.int64(1) << (2 * p_l)) | (np.int64(2) << (2 * p_r))


def pair_right_star_and_pos(words2_arr, new_pos, w):
    n = len(words2_arr)
    p_r2 = np.full(n, -1, dtype=np.int32)
    for i in range(w):
        p_r2[((words2_arr >> (2 * i)) & 3) == 3] = i
    lo = np.minimum(p_r2, new_pos)
    hi = np.maximum(p_r2, new_pos)
    out = words2_arr & ~(np.int64(3) << (2 * p_r2)) & ~(np.int64(3) << (2 * new_pos))
    return out | (np.int64(1) << (2 * lo)) | (np.int64(2) << (2 * hi))


def attach_L_c0_int(vec_rb, rb_words, W_target, w, p, q, round_up,
                    forbid_star_merge=False, pair_stars_to_v0=False, W0_target=None):
    L = w + 1
    nz = np.flatnonzero(vec_rb != 0)
    ws = rb_words[nz] << 2
    add_r = (q - 1) if round_up else 0
    assert int(vec_rb.max()) * p + q < (1 << 62)
    vals = (vec_rb[nz] * p + add_r) // q
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    out_t = np.zeros(len(W_target), dtype=np.int64) if W_target is not None else None
    out_m0 = np.zeros(len(W0_target), dtype=np.int64) if W0_target is not None else None

    def emit(tw_raw, vv):
        if len(tw_raw) == 0: return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            scatter(out_m0, np.searchsorted(W0_target, tw0), vv)
        else:
            scatter(out_t, np.searchsorted(W_target, tw_raw), vv)

    m0 = (a0 == 0)
    if np.any(m0):
        emit(base0[m0] | np.int64(3), vals[m0])
        if w > 1:
            emit(base0[m0] | (np.int64(3) << 2), vals[m0])
    m1 = (a0 == 1)
    if np.any(m1):
        pp = find_partner_vec(ws[m1], 1, +1, L)
        tw = (base0[m1] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
        emit(tw, vals[m1])
    m3 = (a0 == 3)
    if np.any(m3) and not forbid_star_merge:
        scatter(out_m0, np.searchsorted(W0_target, base0[m3]), vals[m3])
    return out_t, out_m0


def attach_R_lastcol_int(vec_in, W_in, w, p, q, round_up, mode, W_out):
    L = w + 1
    nz = np.flatnonzero(vec_in != 0)
    ws = W_in[nz]
    add_r = (q - 1) if round_up else 0
    assert int(vec_in.max()) * p + q < (1 << 62)
    vals = (vec_in[nz] * p + add_r) // q
    hr = (ws >> (2 * (w - 1))) & 3
    ar = (ws >> (2 * w)) & 3
    clr = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
    base = ws & clr

    if mode == 'v1_to_v2_and_mrg0':
        rb2_w, rb0_w = W_out
        out2 = np.zeros(len(rb2_w), dtype=np.int64)
        out0 = np.zeros(len(rb0_w), dtype=np.int64)
        m = (hr == 0) & (ar == 0)
        if np.any(m): scatter(out2, np.searchsorted(rb2_w, base[m] | (np.int64(3) << (2 * (w - 1)))), vals[m])
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(ws[m], w - 1, -1, L)
            scatter(out2, np.searchsorted(rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))), vals[m])
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(ws[m], w, -1, L)
            scatter(out2, np.searchsorted(rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))), vals[m])
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m): scatter(out0, np.searchsorted(rb0_w, base[m]), vals[m])
        return out2, out0

    out = np.zeros(len(W_out), dtype=np.int64)

    def emit_pos(sub_b, new_p, sub_v):
        if len(sub_v) == 0: return
        if mode == 'v0_to_v1':
            tw = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
        elif mode == 'v1_pair_to_v0':
            tw2 = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
            tw = pair_two_stars_to_v0(tw2, w)
        elif mode == 'v2_pair_r_to_v1':
            tw = pair_right_star_and_pos(sub_b, new_p, w)
        scatter(out, np.searchsorted(W_out, tw), sub_v)

    m = (hr == 0) & (ar == 0)
    if np.any(m): emit_pos(base[m], np.full(np.sum(m), w - 1, dtype=np.int32), vals[m])
    m = (hr == 2) & (ar == 0)
    if np.any(m): emit_pos(base[m], find_partner_vec(ws[m], w - 1, -1, L), vals[m])
    m = (hr == 0) & (ar == 2)
    if np.any(m): emit_pos(base[m], find_partner_vec(ws[m], w, -1, L), vals[m])
    return out


def higham_bincount_mul_hi(vec_f, z_src, z_dst, N, z_hi):
    """Higham Theorem 3.1 outward-rounded upper bound on z * sum_{src->dst} vec[src] (max in-degree <= 8)."""
    if len(z_src) == 0:
        return np.zeros(N, dtype=np.float64)
    # <= 8 nonnegative summands per bin -> relative error <= 8u/(1-8u) < 16u; then * z_hi adds <= 2u!
    s_f = np.bincount(z_dst, weights=vec_f[z_src], minlength=N)
    return (s_f * z_hi) * (1.0 + 20.0 * EPS_U) + SUBNORM_PAD


def apply_col_range_hi_f(vec, ops, N, c_start, c_end, z_hi):
    for c in range(c_start, c_end):
        stay, z_src, z_dst = ops[c]
        nxt = higham_bincount_mul_hi(vec, z_src, z_dst, N, z_hi)
        nxt[stay] = add_hi(nxt[stay], vec[stay])
        vec = nxt
    return vec


def apply_row_hi_f(cur_rb, sh_idx, rb_idx, ops, N, z_hi):
    vec = np.zeros(N, dtype=np.float64)
    vec[sh_idx] = cur_rb
    vec = apply_col_range_hi_f(vec, ops, N, 0, len(ops), z_hi)
    return vec[rb_idx]


def attach_L_c0_hi_f(vec_rb, rb_words, W_target, w, z_hi,
                     forbid_star_merge=False, pair_stars_to_v0=False, W0_target=None):
    L = w + 1
    nz = np.flatnonzero(vec_rb != 0.0)
    ws = rb_words[nz] << 2
    vals = scalar_mul_hi(z_hi, vec_rb[nz])
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    out_t = np.zeros(len(W_target), dtype=np.float64) if W_target is not None else None
    out_m0 = np.zeros(len(W0_target), dtype=np.float64) if W0_target is not None else None

    def emit(tw_raw, vv):
        if len(tw_raw) == 0: return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            idx = np.searchsorted(W0_target, tw0)
            s_add = bins_upper(idx, weights=vv, minlength=len(W0_target))
            out_m0[:] = add_hi(out_m0, s_add)
        else:
            idx = np.searchsorted(W_target, tw_raw)
            s_add = bins_upper(idx, weights=vv, minlength=len(W_target))
            out_t[:] = add_hi(out_t, s_add)

    m0 = (a0 == 0)
    if np.any(m0):
        emit(base0[m0] | np.int64(3), vals[m0])
        if w > 1:
            emit(base0[m0] | (np.int64(3) << 2), vals[m0])
    m1 = (a0 == 1)
    if np.any(m1):
        pp = find_partner_vec(ws[m1], 1, +1, L)
        tw = (base0[m1] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
        emit(tw, vals[m1])
    m3 = (a0 == 3)
    if np.any(m3) and not forbid_star_merge:
        idx = np.searchsorted(W0_target, base0[m3])
        s_add = bins_upper(idx, weights=vals[m3], minlength=len(W0_target))
        out_m0[:] = add_hi(out_m0, s_add)
    return out_t, out_m0


def attach_R_lastcol_hi_f(vec_in, W_in, w, z_hi, mode, W_out):
    L = w + 1
    nz = np.flatnonzero(vec_in != 0.0)
    ws = W_in[nz]
    vals = scalar_mul_hi(z_hi, vec_in[nz])
    hr = (ws >> (2 * (w - 1))) & 3
    ar = (ws >> (2 * w)) & 3
    clr = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
    base = ws & clr

    def add_bin(arr, target_w, tw, vv):
        if len(vv) == 0: return
        idx = np.searchsorted(target_w, tw)
        s_add = bins_upper(idx, weights=vv, minlength=len(target_w))
        arr[:] = add_hi(arr, s_add)

    if mode == 'v1_to_v2_and_mrg0':
        rb2_w, rb0_w = W_out
        out2 = np.zeros(len(rb2_w), dtype=np.float64)
        out0 = np.zeros(len(rb0_w), dtype=np.float64)
        m = (hr == 0) & (ar == 0)
        if np.any(m): add_bin(out2, rb2_w, base[m] | (np.int64(3) << (2 * (w - 1))), vals[m])
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(ws[m], w - 1, -1, L)
            add_bin(out2, rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)), vals[m])
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(ws[m], w, -1, L)
            add_bin(out2, rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)), vals[m])
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m): add_bin(out0, rb0_w, base[m], vals[m])
        return out2, out0

    out = np.zeros(len(W_out), dtype=np.float64)

    def emit_pos(sub_b, new_p, sub_v):
        if len(sub_v) == 0: return
        if mode == 'v0_to_v1':
            tw = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
        elif mode == 'v1_pair_to_v0':
            tw2 = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
            tw = pair_two_stars_to_v0(tw2, w)
        elif mode == 'v2_pair_r_to_v1':
            tw = pair_right_star_and_pos(sub_b, new_p, w)
        add_bin(out, W_out, tw, sub_v)

    m = (hr == 0) & (ar == 0)
    if np.any(m): emit_pos(base[m], np.full(np.sum(m), w - 1, dtype=np.int32), vals[m])
    m = (hr == 2) & (ar == 0)
    if np.any(m): emit_pos(base[m], find_partner_vec(ws[m], w - 1, -1, L), vals[m])
    m = (hr == 0) & (ar == 2)
    if np.any(m): emit_pos(base[m], find_partner_vec(ws[m], w, -1, L), vals[m])
    return out


def add_exact_geom_tail_hi_f(sum_vec, cur_vec, nxt_vec, label):
    """Higham outward-rounded geometric tail upper bound on sum_{k>=1} T^k cur_vec (zero ULP floor!)."""
    nz = nxt_vec > 0.0
    if not np.any(nz):
        return sum_vec
    if np.any(cur_vec[nz] == 0.0):
        raise ValueError(f"Zero cur in float geometric tail ({label})")
    ratios = np.nextafter(nxt_vec[nz] / cur_vec[nz], np.inf)
    gam = float(np.max(ratios))
    if not (0.0 <= gam < 1.0):
        raise ValueError(f"Geometric tail did not contract ({label}): gam={gam}")
    fac = float(np.nextafter(gam / np.nextafter(1.0 - gam, 0.0), np.inf))
    return add_hi(sum_vec, scalar_mul_hi(fac, cur_vec))


def solve_bw_and_3port_certified(w, G, p, q, need_upper, G1, P1, G0, P0, G2, P2_v2, P2_v0,
                                 need_A_lo=True, need_A_hi=True):
    """Compute rigorous [lo, hi] enclosures for B_w(z) and (optionally) A_w(a, b) at exact rational z = p/q!
    Memory-disciplined: builds V_2 only when A_w is requested, merges Case 2 after c=0, and chunks gluing."""
    t0 = time.time()
    if w == 1:
        zf = Fraction(p, q)
        bw_ex = zf * (1 + zf) / (1 - zf)
        bl = float(bw_ex)
        while Fraction(bl) > bw_ex: bl = float(np.nextafter(bl, 0.0))
        bh = float(bw_ex)
        while Fraction(bh) < bw_ex: bh = float(np.nextafter(bh, np.inf))
        A_lo = np.zeros((G, G), dtype=np.float64)
        A_hi = np.zeros((G, G), dtype=np.float64)
        for a in range(1, G + 1):
            za2 = zf ** (a + 2)
            for b in range(1, G + 1):
                val = za2 * (1 + zf - (zf ** b)) / (1 - zf)
                fl = float(val)
                while Fraction(fl) > val: fl = float(np.nextafter(fl, 0.0))
                fh = float(val)
                while Fraction(fh) < val: fh = float(np.nextafter(fh, np.inf))
                A_lo[a - 1, b - 1] = fl
                A_hi[a - 1, b - 1] = fh
        return bl, (bh if need_upper else None), (A_lo if need_A_lo else None), (A_hi if (need_upper and need_A_hi) else None), time.time() - t0

    L = w + 1
    _, z_hi = z_interval(p, q)
    M0 = min(60, 20 + 2 * w)
    M1 = min(135, 35 + 6 * w)
    need_any_A = need_A_lo or (need_upper and need_A_hi)

    # Fast B_w-only sequential path (frees V_0 ops before allocating V_1 ops; never allocates V_2!)
    if not need_any_A:
        W0 = gen_words(L, 0); N0 = len(W0)
        rb0_mask = ((W0 >> (2 * w)) & 3) == 0; rb0_w = W0[rb0_mask]
        rb0_idx = np.flatnonzero(rb0_mask).astype(np.int32)
        sh0_idx = np.searchsorted(W0, rb0_w << 2).astype(np.int32)
        ops0 = build_col_ops(W0, w)
        m0_arr, p0_arr, cnt0 = compress_occ(rb0_w, w)

        u0_i = np.zeros(len(rb0_w), dtype=np.int64)
        cur0 = np.zeros(len(rb0_w), dtype=np.int64); cur0[0] = SCALE_INT
        for _ in range(M0):
            u0_i += cur0
            nxt0 = apply_row_int(cur0, sh0_idx, rb0_idx, ops0, N0, p, q, False)
            nxt0[0] = 0
            cur0 = nxt0
        u0_i += cur0
        assert int(u0_i.max()) < (1 << 52)
        u0_f_lo = u0_i.astype(np.float64) / SCALE_F

        u0_f_hi = None
        if need_upper:
            u0_f_hi = np.zeros(len(rb0_w), dtype=np.float64)
            cur0_f = np.zeros(len(rb0_w), dtype=np.float64); cur0_f[0] = 1.0
            for _ in range(M0):
                u0_f_hi = add_hi(u0_f_hi, cur0_f)
                nxt0_f = apply_row_hi_f(cur0_f, sh0_idx, rb0_idx, ops0, N0, z_hi)
                nxt0_f[0] = 0.0
                cur0_f = nxt0_f
            u0_f_hi = add_hi(u0_f_hi, cur0_f)
            nxt0_f = apply_row_hi_f(cur0_f, sh0_idx, rb0_idx, ops0, N0, z_hi)
            nxt0_f[0] = 0.0
            u0_f_hi = add_exact_geom_tail_hi_f(u0_f_hi, cur0_f, nxt0_f, f"V0 w={w}")

        del W0, ops0, rb0_mask, rb0_idx, sh0_idx

        W1 = gen_words(L, 1); N1 = len(W1)
        rb1_mask = ((W1 >> (2 * w)) & 3) == 0; rb1_w = W1[rb1_mask]
        rb1_idx = np.flatnonzero(rb1_mask).astype(np.int32)
        sh1_idx = np.searchsorted(W1, rb1_w << 2).astype(np.int32)
        ops1 = build_col_ops(W1, w)
        mir1_idx = np.searchsorted(rb1_w, mirror_words(rb1_w, w)).astype(np.int32)
        m1_arr, p1_arr, cnt1 = compress_occ(rb1_w, w)

        # Lower bound B_w
        v1_L, _ = attach_L_c0_int(u0_i, rb0_w, W1, w, p, q, False)
        v1_L_mid = apply_col_range_int(v1_L, ops1, N1, 1, w - 1, p, q, False)
        f1_i = apply_col_range_int(v1_L_mid, ops1, N1, w - 1, w, p, q, False)[rb1_idx]
        b1_i = f1_i[mir1_idx]
        F1_i = np.zeros(len(rb1_w), dtype=np.int64)
        cur1 = f1_i.copy()
        for _ in range(M1):
            F1_i += cur1
            cur1 = apply_row_int(cur1, sh1_idx, rb1_idx, ops1, N1, p, q, False)
        F1_i += cur1
        assert int(F1_i.max()) < (1 << 52)
        F1_f = F1_i.astype(np.float64) / SCALE_F
        b1_f = b1_i.astype(np.float64) / SCALE_F

        nz_r = np.flatnonzero(v1_L_mid != 0)
        ws_r = W1[nz_r]; vs_r_i = (v1_L_mid[nz_r] * p) // q
        hr = (ws_r >> (2 * (w - 1))) & 3; ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        b_same_int = sum(map(int,vs_r_i[m_mrg]))
        assert b_same_int < (1 << 52)
        B_same = float(b_same_int) / SCALE_F
        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00): v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1)))); v2_v_l.append(vs_r_i[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_i[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_i[m_02])
        if v2_w_l:
            g2_w = np.concatenate(v2_w_l); g2_vi = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(0, w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len); i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0: continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f_lo[i0]
                X_i = np.zeros((len(P2_v2[k]), len(u_masks)), dtype=np.int64)
                scatter(X_i, (np.searchsorted(P2_v2[k], p2_a[i2]), np.searchsorted(u_masks, m2_a[i2])), g2_vi[i2])
                X = X_i.astype(np.float64) / SCALE_F
                B_same = float(add_lo(B_same, sum_lo(mm_lo(G2[k], Y) * X)))
        B_lt = 0.0
        for k in range(0, (w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0: continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1]); row = np.searchsorted(P1[k], p1_arr[i1])
            X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X[row, col] = F1_f[i1]; Y[row, col] = b1_f[i1]
            B_lt = float(add_lo(B_lt, sum_lo(mm_lo(G1[k], Y) * X)))
        B_lo = float(add_lo(B_same, 2.0 * B_lt))

        B_hi = None
        if need_upper:
            v1_L, _ = attach_L_c0_hi_f(u0_f_hi, rb0_w, W1, w, z_hi)
            v1_L_mid = apply_col_range_hi_f(v1_L, ops1, N1, 1, w - 1, z_hi)
            f1_f = apply_col_range_hi_f(v1_L_mid, ops1, N1, w - 1, w, z_hi)[rb1_idx]
            b1_f = f1_f[mir1_idx]
            F1_f = np.zeros(len(rb1_w), dtype=np.float64)
            cur1_f = f1_f.copy()
            for _ in range(M1):
                F1_f = add_hi(F1_f, cur1_f)
                cur1_f = apply_row_hi_f(cur1_f, sh1_idx, rb1_idx, ops1, N1, z_hi)
            F1_f = add_hi(F1_f, cur1_f)
            nxt1_f = apply_row_hi_f(cur1_f, sh1_idx, rb1_idx, ops1, N1, z_hi)
            F1_f = add_exact_geom_tail_hi_f(F1_f, cur1_f, nxt1_f, f"V1 w={w}")

            nz_r = np.flatnonzero(v1_L_mid != 0.0)
            ws_r = W1[nz_r]; vs_r_f = scalar_mul_hi(z_hi, v1_L_mid[nz_r])
            hr = (ws_r >> (2 * (w - 1))) & 3; ar = (ws_r >> (2 * w)) & 3
            base_r = ws_r & clr_r
            m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
            B_same = sum_hi(vs_r_f[m_mrg])
            v2_w_l, v2_v_l = [], []
            m_00 = (hr == 0) & (ar == 0)
            if np.any(m_00): v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1)))); v2_v_l.append(vs_r_f[m_00])
            m_20 = (hr == 2) & (ar == 0)
            if np.any(m_20):
                pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
                v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_f[m_20])
            m_02 = (hr == 0) & (ar == 2)
            if np.any(m_02):
                pp = find_partner_vec(ws_r[m_02], w, -1, L)
                v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_f[m_02])
            if v2_w_l:
                g2_w = np.concatenate(v2_w_l); g2_vf = np.concatenate(v2_v_l)
                m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
                for k in range(0, w // 2):
                    m_len = 2 * k + 2
                    i2 = np.flatnonzero(cnt2 == m_len); i0 = np.flatnonzero(cnt0 == m_len)
                    if len(i2) == 0 or len(i0) == 0: continue
                    u_masks = np.unique(m0_arr[i0])
                    Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                    Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f_hi[i0]
                    n_p2 = len(P2_v2[k]); n_m = len(u_masks)
                    flat = np.searchsorted(P2_v2[k], p2_a[i2]) * n_m + np.searchsorted(u_masks, m2_a[i2])
                    X = (bins_upper(flat, weights=g2_vf[i2], minlength=n_p2 * n_m)).reshape(n_p2, n_m)
                    B_same = float(add_hi(B_same, sum_hi(mm_hi(G2[k], Y) * X)))
            B_lt = 0.0
            for k in range(0, (w + 1) // 2):
                m_len = 2 * k + 1
                i1 = np.flatnonzero(cnt1 == m_len)
                if len(i1) == 0: continue
                u_masks = np.unique(m1_arr[i1])
                col = np.searchsorted(u_masks, m1_arr[i1]); row = np.searchsorted(P1[k], p1_arr[i1])
                X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
                Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
                X[row, col] = F1_f[i1]; Y[row, col] = b1_f[i1]
                B_lt = float(add_hi(B_lt, sum_hi(mm_hi(G1[k], Y) * X)))
            B_hi = float(add_hi(B_same, 2.0 * B_lt))
        return B_lo, B_hi, None, None, time.time() - t0

    W0 = gen_words(L, 0); N0 = len(W0)
    rb0_mask = ((W0 >> (2 * w)) & 3) == 0; rb0_w = W0[rb0_mask]
    rb0_idx = np.flatnonzero(rb0_mask).astype(np.int32)
    sh0_idx = np.searchsorted(W0, rb0_w << 2).astype(np.int32)
    ops0 = build_col_ops(W0, w)

    W1 = gen_words(L, 1); N1 = len(W1)
    rb1_mask = ((W1 >> (2 * w)) & 3) == 0; rb1_w = W1[rb1_mask]
    rb1_idx = np.flatnonzero(rb1_mask).astype(np.int32)
    sh1_idx = np.searchsorted(W1, rb1_w << 2).astype(np.int32)
    ops1 = build_col_ops(W1, w)
    mir1_idx = np.searchsorted(rb1_w, mirror_words(rb1_w, w)).astype(np.int32)

    W2 = gen_words(L, 2); N2 = len(W2)
    rb2_mask = ((W2 >> (2 * w)) & 3) == 0; rb2_w = W2[rb2_mask]
    rb2_idx = np.flatnonzero(rb2_mask).astype(np.int32)
    sh2_idx = np.searchsorted(W2, rb2_w << 2).astype(np.int32)
    ops2 = build_col_ops(W2, w, words0=W0)

    # Precompute occupancy compression once per width w!
    m0_arr, p0_arr, cnt0 = compress_occ(rb0_w, w)
    m1_arr, p1_arr, cnt1 = compress_occ(rb1_w, w)

    def glue_chunked(A_mat, U_arr, D_arr, m_arr, p_arr, cnt_arr, G_dict, P_dict, k_range, m_len_fn, mm, a_fn):
        CHUNK = 256
        for k in k_range:
            m_len = m_len_fn(k)
            idx_k = np.flatnonzero(cnt_arr == m_len)
            if len(idx_k) == 0: continue
            u_masks = np.unique(m_arr[idx_k])
            col_all = np.searchsorted(u_masks, m_arr[idx_k])
            row_all = np.searchsorted(P_dict[k], p_arr[idx_k])
            n_p = len(P_dict[k]); n_m_tot = len(u_masks)
            Gk = G_dict[k]
            for c0 in range(0, n_m_tot, CHUNK):
                c1 = min(c0 + CHUNK, n_m_tot)
                n_m = c1 - c0
                sel = (col_all >= c0) & (col_all < c1)
                if not np.any(sel): continue
                ix = idx_k[sel]; rr = row_all[sel]; cc = col_all[sel] - c0
                U_blk = np.zeros((G, n_p * n_m), dtype=np.float64)
                D_blk = np.zeros((n_p, G * n_m), dtype=np.float64)
                U_blk[:, rr * n_m + cc] = U_arr[:, ix]
                for g in range(G): D_blk[rr, g * n_m + cc] = D_arr[g, ix]
                GD = mm(Gk, D_blk)
                GD_mat = GD.reshape(n_p, G, n_m).transpose(1, 0, 2).reshape(G, n_p * n_m)
                A_mat = a_fn(A_mat, mm(U_blk, GD_mat.T))
        return A_mat

    def run_lower_int():
        mm = mm_lo; s_fn = sum_lo; a_fn = add_lo

        # 1. u0_rb = (I - T_0)^{-1} e_empty in bit-exact scaled int64 (lower bound)!
        u0_i = np.zeros(len(rb0_w), dtype=np.int64)
        cur0 = np.zeros(len(rb0_w), dtype=np.int64); cur0[0] = SCALE_INT
        for _ in range(M0):
            u0_i += cur0
            nxt0 = apply_row_int(cur0, sh0_idx, rb0_idx, ops0, N0, p, q, False)
            nxt0[0] = 0
            cur0 = nxt0
        u0_i += cur0

        # 2. f1_rb, b1_rb, F1_L in bit-exact scaled int64 (lower bound)!
        v1_L, _ = attach_L_c0_int(u0_i, rb0_w, W1, w, p, q, False)
        v1_L_mid = apply_col_range_int(v1_L, ops1, N1, 1, w - 1, p, q, False)
        f1_i = apply_col_range_int(v1_L_mid, ops1, N1, w - 1, w, p, q, False)[rb1_idx]
        b1_i = f1_i[mir1_idx]

        F1_i = np.zeros(len(rb1_w), dtype=np.int64)
        cur1 = f1_i.copy()
        for _ in range(M1):
            F1_i += cur1
            cur1 = apply_row_int(cur1, sh1_idx, rb1_idx, ops1, N1, p, q, False)
        F1_i += cur1

        assert int(u0_i.max()) < (1 << 52) and int(F1_i.max()) < (1 << 52)
        u0_f = u0_i.astype(np.float64) / SCALE_F
        F1_f = F1_i.astype(np.float64) / SCALE_F
        b1_f = b1_i.astype(np.float64) / SCALE_F

        # 3. B_w = B_same + 2 * B_lt
        nz_r = np.flatnonzero(v1_L_mid != 0)
        ws_r = W1[nz_r]
        vs_r_i = (v1_L_mid[nz_r] * p) // q
        hr = (ws_r >> (2 * (w - 1))) & 3; ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        b_same_int = sum(map(int,vs_r_i[m_mrg]))
        assert b_same_int < (1 << 52)
        B_same = float(b_same_int) / SCALE_F

        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00): v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1)))); v2_v_l.append(vs_r_i[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_i[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_i[m_02])

        if v2_w_l:
            g2_w = np.concatenate(v2_w_l); g2_vi = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(0, w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len); i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0: continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f[i0]
                X_i = np.zeros((len(P2_v2[k]), len(u_masks)), dtype=np.int64)
                scatter(X_i, (np.searchsorted(P2_v2[k], p2_a[i2]), np.searchsorted(u_masks, m2_a[i2])), g2_vi[i2])
                X = X_i.astype(np.float64) / SCALE_F
                GY = mm(G2[k], Y)
                B_same = float(a_fn(B_same, s_fn(GY * X)))

        B_lt = 0.0
        for k in range(0, (w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0: continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1]); row = np.searchsorted(P1[k], p1_arr[i1])
            X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X[row, col] = F1_f[i1]; Y[row, col] = b1_f[i1]
            GY = mm(G1[k], Y)
            B_lt = float(a_fn(B_lt, s_fn(GY * X)))
        Bw = float(a_fn(B_same, 2.0 * B_lt))
        if not need_A_lo:
            return Bw, None

        # 4. 3-port A_w Case 1 (y_L <= a - 1) in bit-exact scaled int64!
        v1_tmp = np.zeros(N1, dtype=np.int64); v1_tmp[sh1_idx] = F1_i
        v1_tmp = apply_col_range_int(v1_tmp, ops1, N1, 0, w - 1, p, q, False)
        u0_y0 = (attach_R_lastcol_int(v1_tmp, W1, w, p, q, False, 'v1_pair_to_v0', rb0_w) +
                 attach_R_lastcol_int(v1_L_mid, W1, w, p, q, False, 'v1_pair_to_v0', rb0_w))
        cur_u0 = u0_y0; cur_u1 = b1_i.copy()

        U0_bot = np.zeros((G, len(rb0_w)), dtype=np.float64)
        U1_bot_i = np.zeros((G, len(rb1_w)), dtype=np.int64)
        for a in range(1, G + 1):
            assert int(cur_u0.max()) < (1 << 52)
            U0_bot[a - 1] = cur_u0.astype(np.float64) / SCALE_F
            U1_bot_i[a - 1] = cur_u1
            if a < G:
                nxt_u0 = apply_row_int(cur_u0, sh0_idx, rb0_idx, ops0, N0, p, q, False)
                _, inj_v0 = attach_L_c0_int(cur_u1, rb1_w, None, w, p, q, False,
                                            forbid_star_merge=True, pair_stars_to_v0=True, W0_target=W0)
                inj_v0 = apply_col_range_int(inj_v0, ops0, N0, 1, w, p, q, False)[rb0_idx]
                cur_u0 = nxt_u0 + inj_v0
                cur_u1 = apply_row_int(cur_u1, sh1_idx, rb1_idx, ops1, N1, p, q, False)

        D0_top = np.zeros((G, len(rb0_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v1_t = np.zeros(N1, dtype=np.int64); v1_t[sh1_idx] = U1_bot_i[b - 1]
            v1_t = apply_col_range_int(v1_t, ops1, N1, 0, w - 1, p, q, False)
            d0_i = attach_R_lastcol_int(v1_t, W1, w, p, q, False, 'v1_pair_to_v0', rb0_w)
            assert int(d0_i.max()) < (1 << 52)
            D0_top[b - 1] = d0_i.astype(np.float64) / SCALE_F

        A_mat = np.zeros((G, G), dtype=np.float64)
        A_mat = glue_chunked(A_mat, U0_bot, D0_top, m0_arr, p0_arr, cnt0, G0, P0,
                             range(1, w // 2 + 1), lambda k: 2 * k, mm, a_fn)
        del U0_bot, D0_top

        # 5. 3-port A_w Case 2 (y_L >= a) in bit-exact scaled int64 (MERGED after c = 0 -> 2x faster!)
        c2_gt, c0_gt = attach_R_lastcol_int(v1_tmp, W1, w, p, q, False, 'v1_to_v2_and_mrg0', (rb2_w, rb0_w))
        c2_eq, c0_eq = attach_R_lastcol_int(v1_L_mid, W1, w, p, q, False, 'v1_to_v2_and_mrg0', (rb2_w, rb0_w))
        cur2 = c2_gt + c2_eq; cur0_c2 = c0_gt + c0_eq

        D1_top = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v2_r = np.zeros(N2, dtype=np.int64); v2_r[sh2_idx] = cur2
            v0_r = np.zeros(N0, dtype=np.int64); v0_r[sh0_idx] = cur0_c2
            # Step c = 0 on (v0_r, v2_r)
            s0, zs0, zd0 = ops0[0]
            n0 = exact_bincount_mul(v0_r, zs0, zd0, N0, p, q, False); n0[s0] += v0_r[s0]
            s2, zs2, zd2, ms, md0 = ops2[0]
            n2 = exact_bincount_mul(v2_r, zs2, zd2, N2, p, q, False); n2[s2] += v2_r[s2]
            if len(ms): n0 += exact_bincount_mul(v2_r, ms, md0, N0, p, q, False)
            # Inject L at c = 0 and merge immediately (exact linearity!)
            v2_inj, v0_inj = attach_L_c0_int(U1_bot_i[b - 1], rb1_w, W2, w, p, q, False,
                                             forbid_star_merge=False, pair_stars_to_v0=False, W0_target=W0)
            v0_tot = n0 + v0_inj; v2_tot = n2 + v2_inj
            # Run c = 1..w-2 ONCE on merged (v0_tot, v2_tot)!
            for c in range(1, w - 1):
                s0, zs0, zd0 = ops0[c]
                n0 = exact_bincount_mul(v0_tot, zs0, zd0, N0, p, q, False); n0[s0] += v0_tot[s0]
                s2, zs2, zd2, ms, md0 = ops2[c]
                n2 = exact_bincount_mul(v2_tot, zs2, zd2, N2, p, q, False); n2[s2] += v2_tot[s2]
                if len(ms): n0 += exact_bincount_mul(v2_tot, ms, md0, N0, p, q, False)
                v0_tot, v2_tot = n0, n2
            d1_i = (attach_R_lastcol_int(v0_tot, W0, w, p, q, False, 'v0_to_v1', rb1_w) +
                    attach_R_lastcol_int(v2_tot, W2, w, p, q, False, 'v2_pair_r_to_v1', rb1_w))
            assert int(d1_i.max()) < (1 << 52)
            D1_top[b - 1] = d1_i.astype(np.float64) / SCALE_F

            if b < G:
                s0, zs0, zd0 = ops0[w - 1]
                n0 = exact_bincount_mul(v0_tot, zs0, zd0, N0, p, q, False); n0[s0] += v0_tot[s0]
                s2, zs2, zd2, ms, md0 = ops2[w - 1]
                n2 = exact_bincount_mul(v2_tot, zs2, zd2, N2, p, q, False); n2[s2] += v2_tot[s2]
                if len(ms): n0 += exact_bincount_mul(v2_tot, ms, md0, N0, p, q, False)
                cur2 = n2[rb2_idx]; cur0_c2 = n0[rb0_idx]

        U1_bot_f = U1_bot_i.astype(np.float64) / SCALE_F
        del U1_bot_i
        A_mat = glue_chunked(A_mat, U1_bot_f, D1_top, m1_arr, p1_arr, cnt1, G1, P1,
                             range(0, (w + 1) // 2), lambda k: 2 * k + 1, mm, a_fn)
        return Bw, A_mat

    def run_upper_hi_f():
        mm = mm_hi; s_fn = sum_hi; a_fn = add_hi

        # 1. u0_rb upper bound in Higham outward-rounded float64 + exact geometric tail!
        u0_f = np.zeros(len(rb0_w), dtype=np.float64)
        cur0 = np.zeros(len(rb0_w), dtype=np.float64); cur0[0] = 1.0
        for _ in range(M0):
            u0_f = add_hi(u0_f, cur0)
            nxt0 = apply_row_hi_f(cur0, sh0_idx, rb0_idx, ops0, N0, z_hi)
            nxt0[0] = 0.0
            cur0 = nxt0
        u0_f = add_hi(u0_f, cur0)
        nxt0 = apply_row_hi_f(cur0, sh0_idx, rb0_idx, ops0, N0, z_hi)
        nxt0[0] = 0.0
        u0_f = add_exact_geom_tail_hi_f(u0_f, cur0, nxt0, f"V0 w={w}")

        # 2. f1_rb, b1_rb, F1_L upper bound + exact geometric tail!
        v1_L, _ = attach_L_c0_hi_f(u0_f, rb0_w, W1, w, z_hi)
        v1_L_mid = apply_col_range_hi_f(v1_L, ops1, N1, 1, w - 1, z_hi)
        f1_f = apply_col_range_hi_f(v1_L_mid, ops1, N1, w - 1, w, z_hi)[rb1_idx]
        b1_f = f1_f[mir1_idx]

        F1_f = np.zeros(len(rb1_w), dtype=np.float64)
        cur1 = f1_f.copy()
        for _ in range(M1):
            F1_f = add_hi(F1_f, cur1)
            cur1 = apply_row_hi_f(cur1, sh1_idx, rb1_idx, ops1, N1, z_hi)
        F1_f = add_hi(F1_f, cur1)
        nxt1 = apply_row_hi_f(cur1, sh1_idx, rb1_idx, ops1, N1, z_hi)
        F1_f = add_exact_geom_tail_hi_f(F1_f, cur1, nxt1, f"V1 w={w}")

        # 3. B_w upper bound
        nz_r = np.flatnonzero(v1_L_mid != 0.0)
        ws_r = W1[nz_r]
        vs_r_f = scalar_mul_hi(z_hi, v1_L_mid[nz_r])
        hr = (ws_r >> (2 * (w - 1))) & 3; ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        B_same = s_fn(vs_r_f[m_mrg])

        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00): v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1)))); v2_v_l.append(vs_r_f[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_f[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))); v2_v_l.append(vs_r_f[m_02])

        if v2_w_l:
            g2_w = np.concatenate(v2_w_l); g2_vf = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(0, w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len); i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0: continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f[i0]
                n_p2 = len(P2_v2[k]); n_m = len(u_masks)
                flat = np.searchsorted(P2_v2[k], p2_a[i2]) * n_m + np.searchsorted(u_masks, m2_a[i2])
                X = (bins_upper(flat, weights=g2_vf[i2], minlength=n_p2 * n_m)).reshape(n_p2, n_m)
                GY = mm(G2[k], Y)
                B_same = float(a_fn(B_same, s_fn(GY * X)))

        B_lt = 0.0
        for k in range(0, (w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0: continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1]); row = np.searchsorted(P1[k], p1_arr[i1])
            X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X[row, col] = F1_f[i1]; Y[row, col] = b1_f[i1]
            GY = mm(G1[k], Y)
            B_lt = float(a_fn(B_lt, s_fn(GY * X)))
        Bw = float(a_fn(B_same, 2.0 * B_lt))
        if not need_A_hi:
            return Bw, None

        # 4. 3-port A_w Case 1 upper bound
        v1_tmp = np.zeros(N1, dtype=np.float64); v1_tmp[sh1_idx] = F1_f
        v1_tmp = apply_col_range_hi_f(v1_tmp, ops1, N1, 0, w - 1, z_hi)
        cur_u0 = add_hi(attach_R_lastcol_hi_f(v1_tmp, W1, w, z_hi, 'v1_pair_to_v0', rb0_w),
                        attach_R_lastcol_hi_f(v1_L_mid, W1, w, z_hi, 'v1_pair_to_v0', rb0_w))
        cur_u1 = b1_f.copy()

        U0_bot = np.zeros((G, len(rb0_w)), dtype=np.float64)
        U1_bot = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for a in range(1, G + 1):
            U0_bot[a - 1] = cur_u0; U1_bot[a - 1] = cur_u1
            if a < G:
                nxt_u0 = apply_row_hi_f(cur_u0, sh0_idx, rb0_idx, ops0, N0, z_hi)
                _, inj_v0 = attach_L_c0_hi_f(cur_u1, rb1_w, None, w, z_hi,
                                             forbid_star_merge=True, pair_stars_to_v0=True, W0_target=W0)
                inj_v0 = apply_col_range_hi_f(inj_v0, ops0, N0, 1, w, z_hi)[rb0_idx]
                cur_u0 = add_hi(nxt_u0, inj_v0)
                cur_u1 = apply_row_hi_f(cur_u1, sh1_idx, rb1_idx, ops1, N1, z_hi)

        D0_top = np.zeros((G, len(rb0_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v1_t = np.zeros(N1, dtype=np.float64); v1_t[sh1_idx] = U1_bot[b - 1]
            v1_t = apply_col_range_hi_f(v1_t, ops1, N1, 0, w - 1, z_hi)
            D0_top[b - 1] = attach_R_lastcol_hi_f(v1_t, W1, w, z_hi, 'v1_pair_to_v0', rb0_w)

        A_mat = np.zeros((G, G), dtype=np.float64)
        A_mat = glue_chunked(A_mat, U0_bot, D0_top, m0_arr, p0_arr, cnt0, G0, P0,
                             range(1, w // 2 + 1), lambda k: 2 * k, mm, a_fn)
        del U0_bot, D0_top

        # 5. 3-port A_w Case 2 upper bound (MERGED after c = 0 -> 2x faster!)
        c2_gt, c0_gt = attach_R_lastcol_hi_f(v1_tmp, W1, w, z_hi, 'v1_to_v2_and_mrg0', (rb2_w, rb0_w))
        c2_eq, c0_eq = attach_R_lastcol_hi_f(v1_L_mid, W1, w, z_hi, 'v1_to_v2_and_mrg0', (rb2_w, rb0_w))
        cur2 = add_hi(c2_gt, c2_eq); cur0_c2 = add_hi(c0_gt, c0_eq)

        D1_top = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v2_r = np.zeros(N2, dtype=np.float64); v2_r[sh2_idx] = cur2
            v0_r = np.zeros(N0, dtype=np.float64); v0_r[sh0_idx] = cur0_c2
            s0, zs0, zd0 = ops0[0]
            n0 = higham_bincount_mul_hi(v0_r, zs0, zd0, N0, z_hi); n0[s0] = add_hi(n0[s0], v0_r[s0])
            s2, zs2, zd2, ms, md0 = ops2[0]
            n2 = higham_bincount_mul_hi(v2_r, zs2, zd2, N2, z_hi); n2[s2] = add_hi(n2[s2], v2_r[s2])
            if len(ms): n0 = add_hi(n0, higham_bincount_mul_hi(v2_r, ms, md0, N0, z_hi))
            v2_inj, v0_inj = attach_L_c0_hi_f(U1_bot[b - 1], rb1_w, W2, w, z_hi,
                                              forbid_star_merge=False, pair_stars_to_v0=False, W0_target=W0)
            v0_tot = add_hi(n0, v0_inj); v2_tot = add_hi(n2, v2_inj)
            for c in range(1, w - 1):
                s0, zs0, zd0 = ops0[c]
                n0 = higham_bincount_mul_hi(v0_tot, zs0, zd0, N0, z_hi); n0[s0] = add_hi(n0[s0], v0_tot[s0])
                s2, zs2, zd2, ms, md0 = ops2[c]
                n2 = higham_bincount_mul_hi(v2_tot, zs2, zd2, N2, z_hi); n2[s2] = add_hi(n2[s2], v2_tot[s2])
                if len(ms): n0 = add_hi(n0, higham_bincount_mul_hi(v2_tot, ms, md0, N0, z_hi))
                v0_tot, v2_tot = n0, n2
            D1_top[b - 1] = add_hi(attach_R_lastcol_hi_f(v0_tot, W0, w, z_hi, 'v0_to_v1', rb1_w),
                                   attach_R_lastcol_hi_f(v2_tot, W2, w, z_hi, 'v2_pair_r_to_v1', rb1_w))

            if b < G:
                s0, zs0, zd0 = ops0[w - 1]
                n0 = higham_bincount_mul_hi(v0_tot, zs0, zd0, N0, z_hi); n0[s0] = add_hi(n0[s0], v0_tot[s0])
                s2, zs2, zd2, ms, md0 = ops2[w - 1]
                n2 = higham_bincount_mul_hi(v2_tot, zs2, zd2, N2, z_hi); n2[s2] = add_hi(n2[s2], v2_tot[s2])
                if len(ms): n0 = add_hi(n0, higham_bincount_mul_hi(v2_tot, ms, md0, N0, z_hi))
                cur2 = n2[rb2_idx]; cur0_c2 = n0[rb0_idx]

        A_mat = glue_chunked(A_mat, U1_bot, D1_top, m1_arr, p1_arr, cnt1, G1, P1,
                             range(0, (w + 1) // 2), lambda k: 2 * k + 1, mm, a_fn)
        return Bw, A_mat

    B_lo, A_lo = run_lower_int()
    B_hi, A_hi = run_upper_hi_f() if need_upper else (None, None)
    return B_lo, B_hi, A_lo, A_hi, time.time() - t0


# ==============================================================================
# PART 2: RIGOROUS 3-CUT -> 3-CUT OPERATORS B^{(w)}_{33} (w = 1..8)
# ==============================================================================

EMPTY_B = -10
OPEN_L_B = -1
OPEN_R_B = -2


def build_B33_engine_exact(w, p, q):
    """Build the single-row transition blocks for B^{(w)}_{33} in EXACT Fraction arithmetic first,
    then bound the rounding of the stored values."""
    t0 = time.time()
    zf = Fraction(p, q)

    def step_row_from_state(state, l_op, r_op):
        slots, mrg = state
        st0 = list(slots) + [EMPTY_B]
        l_ray = st0[0]
        if l_op == 'on':
            if l_ray != EMPTY_B: return {}
            st0[0] = w + 2; st0[w + 2] = 0
        elif l_op == 'off':
            if l_ray == EMPTY_B: return {}
            if l_ray in (OPEN_L_B, OPEN_R_B): st0[w + 2] = l_ray
            else: st0[w + 2] = l_ray; st0[l_ray] = w + 2
            st0[0] = EMPTY_B
        elif l_op == 'openL':
            if l_ray != EMPTY_B or mrg == 1 or (OPEN_L_B in slots): return {}
            st0[w + 2] = OPEN_L_B

        cur = {(tuple(st0), mrg): 0}
        for c in range(w):
            col_slot = c + 1
            nxt = {}
            for (st, mg), wt in cur.items():
                a = st[col_slot]; h = st[w + 2]
                in_ends = []
                if a != EMPTY_B: in_ends.append(a)
                if h != EMPTY_B: in_ends.append(h)
                rt_opts = (1,) if (c == w - 1 and r_op != 'none') else ((0,) if c == w - 1 else (0, 1))
                for go_up in (0, 1):
                    for go_rt in rt_opts:
                        deg = len(in_ends) + go_up + go_rt
                        if deg != 0 and deg != 2: continue
                        if deg == 0:
                            ns = list(st); ns[col_slot] = EMPTY_B; ns[w + 2] = EMPTY_B
                            key = (tuple(ns), mg)
                            assert key not in nxt
                            nxt[key] = wt
                            continue
                        nwt = wt + 1
                        ns = list(st); ns[col_slot] = EMPTY_B; ns[w + 2] = EMPTY_B
                        outs = []
                        if go_up: outs.append(col_slot)
                        if go_rt: outs.append(w + 2)
                        nmg = mg; ok = True
                        if len(in_ends) == 2:
                            e1, e2 = in_ends
                            if a == w + 2 and h == col_slot: ok = False
                            elif (e1 == OPEN_L_B and e2 == OPEN_R_B) or (e1 == OPEN_R_B and e2 == OPEN_L_B): nmg = 1
                            elif e1 in (OPEN_L_B, OPEN_R_B) and e2 in (OPEN_L_B, OPEN_R_B): ok = False
                            elif e1 in (OPEN_L_B, OPEN_R_B): ns[e2] = e1
                            elif e2 in (OPEN_L_B, OPEN_R_B): ns[e1] = e2
                            else:
                                if e1 == e2: ok = False
                                else: ns[e1] = e2; ns[e2] = e1
                        elif len(in_ends) == 1:
                            e1 = in_ends[0]; o1 = outs[0]
                            if e1 in (OPEN_L_B, OPEN_R_B): ns[o1] = e1
                            else: ns[o1] = e1; ns[e1] = o1
                        else:
                            o1, o2 = outs; ns[o1] = o2; ns[o2] = o1
                        if not ok: continue
                        key = (tuple(ns), nmg)
                        assert key not in nxt
                        nxt[key] = nwt
            cur = nxt

        out = {}
        for (st, mg), wt in cur.items():
            h_out = st[w + 2]; r_ray = st[w + 1]
            ns = list(st[:w + 2]); nmg = mg
            if r_op == 'none':
                if h_out != EMPTY_B: continue
            elif r_op == 'on':
                if r_ray != EMPTY_B or h_out == EMPTY_B: continue
                if h_out in (OPEN_L_B, OPEN_R_B): ns[w + 1] = h_out
                else: ns[w + 1] = h_out; ns[h_out] = w + 1
            elif r_op == 'off':
                if r_ray == EMPTY_B or h_out == EMPTY_B: continue
                if h_out == w + 1 and r_ray == w + 2: continue
                ns[w + 1] = EMPTY_B
                e1, e2 = r_ray, h_out
                if (e1 == OPEN_L_B and e2 == OPEN_R_B) or (e1 == OPEN_R_B and e2 == OPEN_L_B): nmg = 1
                elif e1 in (OPEN_L_B, OPEN_R_B) and e2 in (OPEN_L_B, OPEN_R_B): continue
                elif e1 in (OPEN_L_B, OPEN_R_B): ns[e2] = e1
                elif e2 in (OPEN_L_B, OPEN_R_B): ns[e1] = e2
                else:
                    if e1 == e2: continue
                    ns[e1] = e2; ns[e2] = e1
            elif r_op == 'openR':
                if r_ray != EMPTY_B or h_out == EMPTY_B or mg == 1 or (OPEN_R_B in st[:w + 2]): continue
                if h_out == OPEN_L_B: nmg = 1
                elif h_out == OPEN_R_B: continue
                else: ns[h_out] = OPEN_R_B
            key = (tuple(ns), nmg)
            assert key not in out
            out[key] = wt
        return out

    INIT = (tuple([EMPTY_B] * (w + 2)), 0)
    DONE = (tuple([EMPTY_B] * (w + 2)), 1)
    ops_all = [('none', 'none'), ('on', 'none'), ('off', 'none'), ('openL', 'none'),
               ('none', 'on'), ('none', 'off'), ('none', 'openR'),
               ('on', 'on'), ('on', 'off'), ('on', 'openR'),
               ('off', 'on'), ('off', 'off'), ('off', 'openR'),
               ('openL', 'on'), ('openL', 'off'), ('openL', 'openR')]
    smap = {INIT: 0}; slist = [INIT]
    raw_edges = {op: [] for op in ops_all}
    idx = 0
    while idx < len(slist):
        st = slist[idx]
        for op in ops_all:
            res = step_row_from_state(st, op[0], op[1])
            for nst, wt in res.items():
                if nst not in smap:
                    smap[nst] = len(slist); slist.append(nst)
                raw_edges[op].append((idx, smap[nst], wt))
        idx += 1

    # Each sector fixes whether the exterior wires are occupied and
    # whether the two unpaired endpoints have entered the horizontal sweep.
    def sector(st):
        slots, joined = st
        return (slots[0] != EMPTY_B, slots[-1] != EMPTY_B,
                bool(joined or OPEN_L_B in slots), bool(joined or OPEN_R_B in slots))

    sizes, labels, local = {}, [], []
    for st in slist:
        c = sector(st)
        labels.append(c)
        local.append(sizes.get(c, 0))
        sizes[c] = sizes.get(c, 0) + 1
    weights = [zf**e for e in range(w+1)]
    approx = [float(v) for v in weights]
    # Relative error at most 2u. Include that uncertainty in each
    # interval dot product instead of keeping two copies of every block.
    for v,a in zip(weights,approx):
        assert abs(Fraction(a)-v) <= Fraction(1, 2**52)*v
    blocks = {}
    for op, edges in raw_edges.items():
        for u, v, wt in edges:
            a, b = labels[u], labels[v]
            key = (a, b, *op)
            if key not in blocks:
                shape = (sizes[b], sizes[a])
                blocks[key] = np.zeros(shape)
            matrix = blocks[key]
            i, j = local[v], local[u]
            # Incoming and outgoing vertical bits fix all horizontal edges.
            assert matrix[i,j] == 0
            matrix[i,j] = approx[wt]

    log(f"  w={w}: {len(slist)} states, largest sector {max(sizes.values())}, {time.time()-t0:.2f}s")
    return sizes, blocks, local[smap[INIT]], local[smap[DONE]]


class Strip:
    """Row transfer with a bottom pair on the left, and either exit orientation.

    The first two phase indices count the left and right ports already used.
    Parallel matrix columns hold possible gaps between consecutive ports.
    """
    def __init__(self, engine, kind, G, up):
        sizes, blocks, first, last = engine
        self.G = G
        self.up = up
        left = ['on', 'off', 'openL']
        right = ['openR','on','off'] if kind == 'TT' else ['on','off','openR']
        def label(i,j):
            return (i == 1, j == (2 if kind == 'TT' else 1), i == 3,
                    j >= (1 if kind == 'TT' else 3))
        self.ops = {}
        self.sizes = {(i,j):sizes[label(i,j)] for i in range(4) for j in range(4)}
        # (i,j,a,b) advances from (i,j) to (i+a,j+b).
        for i,j in self.sizes:
            for a in range(1 + int(i<3)):
                for b in range(1 + int(j<3)):
                    key = (label(i,j), label(i+a,j+b),
                           left[i] if a else 'none', right[j] if b else 'none')
                    if key in blocks:
                        M = blocks[key]
                    else:
                        M = np.zeros((self.sizes[i+a,j+b], self.sizes[i,j]))
                    self.ops[i,j,a,b] = M

        self.mm = mm = mm_hi if up else mm_lo
        self.add = add_hi if up else add_lo
        def outside(i,j,k):
            T = self.ops[i,j,0,0].copy()
            T[k,k] = 0.0    # no empty rows beyond the support
            e = np.zeros(len(T))
            e[k] = 1
            return geom_series_rig(T.T if i else T, e, 70, up, 'outer')
        self.start = outside(0,0,first)
        self.finish = outside(3,3,last)
        self.from_left = np.zeros((G,self.sizes[1,0]))
        self.from_right = np.zeros((G,self.sizes[2,3]))
        M = self.ops
        self.from_left[0] = mm(M[0,0,1,0],self.start[:,None]).ravel()
        self.from_right[0] = mm(M[2,3,1,0].T,self.finish[:,None]).ravel()
        for k in range(1,G):
            self.from_left[k] = mm(self.from_left[k-1:k],M[1,0,0,0].T)[0]
            self.from_right[k] = mm(self.from_right[k-1:k],M[2,3,0,0])[0]
        self.low = mm(self.from_left,M[1,0,1,0].T)
        self.high = mm(self.from_right,M[1,3,1,0])

    def apply(self, X):
        mm, add, M, G = self.mm, self.add, self.ops, self.G
        # Below all right ports. Left gap arrays are indexed by elapsed
        # distance since the first port or remaining distance to the third.
        L = mm(X.T, self.low)
        H = mm(X, self.high)
        for k in range(G-2,-1,-1):
            L[k] = add(L[k],mm(L[k+1:k+2],M[2,0,0,0].T)[0])
            H[k] = add(H[k],mm(H[k+1:k+2],M[1,3,0,0])[0])
        post = geom_series_rig(M[3,0,0,0], mm(M[2,0,1,0],L[:1].T).ravel(),90,self.up,'post')
        pre = geom_series_rig(M[0,3,0,0].T, mm(M[0,3,1,0].T,H[:1].T).ravel(),90,self.up,'pre')

        def forward(v,j,b):
            a,d,e,f = v
            r = mm(a[None,:], M[0,j,0,b].T)[0]
            s = np.empty((G,self.sizes[1,j+b]))
            s[0] = mm(a[None,:], M[0,j,1,b].T)[0]
            s[1:] = mm(d[:-1], M[1,j,0,b].T)
            t = mm(X.T,mm(d,M[1,j,1,b].T))
            t[:-1] = add(t[:-1],mm(e[1:],M[2,j,0,b].T))
            u = add(mm(f[None,:],M[3,j,0,b].T),mm(e[:1],M[2,j,1,b].T))[0]
            return r,s,t,u

        def backward(v,j,b):
            a,d,e,f = v
            r = add(mm(a[None,:],M[0,j,0,b]),mm(d[:1],M[0,j,1,b]))[0]
            s = mm(mm(X,e),M[1,j,1,b])
            s[:-1] = add(s[:-1],mm(d[1:],M[1,j,0,b]))
            t = np.empty((G,self.sizes[2,j]))
            t[0] = mm(f[None,:],M[2,j,1,b])[0]
            t[1:] = mm(e[:-1],M[2,j,0,b])
            u = mm(f[None,:],M[3,j,0,b])[0]
            return r,s,t,u

        v = forward((self.start,self.from_left,L,post),0,1)
        w = backward((pre,H,self.from_right,self.finish),2,1)
        D = sum(self.sizes[i,2]*m for i,m in enumerate([1,G,G,1]))
        U,V = np.empty((G,D)), np.empty((G,D))
        for k in range(G):
            U[k] = np.concatenate([a.ravel() for a in forward(v,1,1)])
            V[k] = np.concatenate([a.ravel() for a in w])
            if k+1 < G:
                v = forward(v,1,0)
                w = backward(w,2,0)
        return mm(U,V.T)

def geom_series_rig(T_mat, v0, n_iters, round_up, label, reach=None):
    """Rigorous lower/upper bound on sum_{k>=0} T^k v0 for nonnegative T_mat and v0!
    Restricts to exact algebraic reachable subspace `reach`.
    If round_up=True, certifies (I - T) y >= m > 0 for an explicit positive witness y > 0,
    proving rho(T) < 1 and (I - T)^{-1} r <= alpha * y where alpha = max_i (r_i / m_i) rounded up!"""
    mm = mm_hi if round_up else mm_lo
    a_fn = add_hi if round_up else add_lo
    if reach is not None:
        T_sub = T_mat[np.ix_(reach, reach)]
        v_sub = v0[reach].copy()
    else:
        T_sub = T_mat
        v_sub = v0.copy()
    s_sub = np.zeros_like(v_sub)
    cur = v_sub
    for _ in range(n_iters):
        s_sub = a_fn(s_sub, cur)
        cur = mm(T_sub, cur.reshape(-1, 1)).ravel()
    if round_up:
        # Remaining tail is sum_{k>=0} T_sub^k cur = (I - T_sub)^{-1} cur.
        # Construct positive witness y approx (I - T_sub)^{-1} 1 and certify m = y - T_sub y > 0!
        m_dim = len(v_sub)
        ones = np.ones(m_dim, dtype=np.float64)
        y = np.linalg.solve(np.eye(m_dim, dtype=np.float64) - T_sub, ones)
        if not np.all(y > 0.0):
            raise ValueError(f"B33 Neumann witness not strictly positive ({label})")
        Ty_hi = mm_hi(T_sub, y.reshape(-1, 1)).ravel()
        margin = sub_lo(y, Ty_hi)
        if not np.all(margin > 0.0):
            raise ValueError(f"B33 Neumann witness failed certification ({label}): min_margin={float(np.min(margin))}")
        # cur <= alpha * margin <= alpha * (I - T_sub) y => (I - T_sub)^{-1} cur <= alpha * y!
        alpha = float(np.max(np.nextafter(cur / margin, np.inf)))
        s_sub = add_hi(s_sub, scalar_mul_hi(alpha, y))
    else:
        s_sub = a_fn(s_sub, cur)
    if reach is not None:
        out = np.zeros_like(v0)
        out[reach] = s_sub
        return out
    return s_sub


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to retain all checks")
    t_start = time.time()
    log(f"=== Square-Lattice SAW Certified Lower Bound: z = {P_NUM}/{Q_DEN} (mu_lo = {Q_DEN/P_NUM:.6f}), W={W_MAX}, G={G_MAX} ===")

    G1, P1, G0, P0, G2, P2_v2, P2_v0 = build_all_gluing_matrices(7)
    log(f"[Init] Built exact Catalan gluing matrices ({time.time()-t_start:.2f}s)")

    # 2. Compute certified [B_w^-, B_w^+] (w=1..14, B_15^- only) and A_w (A_w^- for 1..14, A_w^+ for 1..13)!
    B_lo, B_hi = {}, {}
    A_lo, A_hi = {}, {}
    I_lo_f, I_hi_f = {}, {}
    P_lo, P_hi = {}, {}

    for w in range(1, W_MAX + 1):
        need_hi = (w < W_MAX)
        need_A_lo = (w <= W_MAX - 1)
        need_A_hi = (w <= W_MAX - 2)
        bl, bh, al, ah, dt = solve_bw_and_3port_certified(
            w, G_MAX, P_NUM, Q_DEN, need_hi, G1, P1, G0, P0, G2, P2_v2, P2_v0,
            need_A_lo=need_A_lo, need_A_hi=need_A_hi
        )
        B_lo[w] = Fraction(bl)
        if need_hi:
            B_hi[w] = Fraction(bh)
            assert B_lo[w] <= B_hi[w], f"Inverted B enclosure at w={w}"
        if need_A_lo:
            A_lo[w] = al
        if need_A_hi:
            A_hi[w] = ah
            assert np.all(al <= ah), f"Inverted A enclosure at w={w}"

        if need_hi:
            il = B_lo[w] - sum(I_hi_f[k] * B_hi[w - k] for k in range(1, w))
            if il < 0: il = Fraction(0, 1)
            ih = B_hi[w] - sum(I_lo_f[k] * B_lo[w - k] for k in range(1, w))
            assert il <= ih
            I_lo_f[w] = il; I_hi_f[w] = ih

        if need_A_lo:
            sub_hi_mat = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for k in range(1, w):
                ih_f = float(I_hi_f[k])
                while Fraction(ih_f) < I_hi_f[k]: ih_f = float(np.nextafter(ih_f, np.inf))
                sub_hi_mat = add_hi(sub_hi_mat, scalar_mul_hi(ih_f, A_hi[w - k]))
            P_lo[w] = sub_lo(A_lo[w], sub_hi_mat)

        if need_A_hi:
            sub_lo_mat = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for k in range(1, w):
                il_f = float(I_lo_f[k])
                while Fraction(il_f) > I_lo_f[k]: il_f = float(np.nextafter(il_f, 0.0))
                sub_lo_mat = add_lo(sub_lo_mat, scalar_mul_lo(il_f, A_lo[w - k]))
            P_hi[w] = sub_hi(A_hi[w], sub_lo_mat)
            assert np.all(P_lo[w] <= P_hi[w])

        if w >= 11 or w == 1:
            gap_b = float(B_hi[w] - B_lo[w]) if need_hi else 0.0
            p_str = f"{np.sum(P_lo[w]):.6f}" if need_A_lo else "(recursive)"
            log(f"  [w={w:2d}] ({dt:5.2f}s) B_lo={float(B_lo[w]):.9f} (gap={gap_b:.2e}), sum(P_lo)={p_str}")

    # 3. Exact Fraction multiplier lower bound on S_small = sum_{i=1}^{W_MAX} I_i!
    q_mult = [Fraction(1, 1)]
    for k in range(1, W_MAX):
        qk = Fraction(1, 1) - sum(B_hi[j] * q_mult[k - j] for j in range(1, k + 1))
        if qk <= 0:
            raise ValueError(f"Non-positive multiplier q_{k} = {float(qk)}")
        q_mult.append(qk)
    S_small_lo = sum(q_mult[W_MAX - s] * B_lo[s] for s in range(1, W_MAX + 1))
    log(f"[Stage 1] Certified small-span mass S_1..{W_MAX} >= {float(S_small_lo):.10f} (exact Fraction)")

    # A selected cut has three crossing edges with successive gaps at most G_MAX.
    # Widths 1..K of the strip between consecutive selected cuts are retained.
    H, K = W_MAX - 1, 8
    engines = {}
    for u in range(1,K+1):
        E = build_B33_engine_exact(u, P_NUM, Q_DEN)
        for up in (False,True):
            engines[u,up] = (Strip(E,'TT',G_MAX,up), Strip(E,'TB',G_MAX,up))
        del E

    # J_u sends 3-port densities to 3-port densities, excluding one-cuts.
    zero = np.zeros((G_MAX,G_MAX))
    def J(u, lo, hi, up):
        X = hi if up else lo
        tt,tb = engines[u,up]
        val = (add_hi if up else add_lo)(tt.apply(X),tb.apply(X).T)
        dot,plus,times,minus = ((dot_prod_lo,add_lo,scalar_mul_lo,sub_hi) if up
                                else (dot_prod_hi,add_hi,scalar_mul_hi,sub_lo))
        P,A,Y = (P_lo,A_lo,lo) if up else (P_hi,A_hi,hi)
        bad = zero
        for k in range(1,u):
            bad = plus(bad,times(2.0*dot(P[k].T,Y),A[u-k]))
        return minus(val,bad)

    # F_u excludes both one-cuts and selected cuts in the interior.
    def increments(low, high, want_hi):
        lower,upper = {},{}
        for u in range(1,K+1):
            value = J(u,low,high,False)
            for i in range(1,u):
                value = sub_lo(value,J(u-i,lower[i],upper[i],True))
            lower[u] = value
            if u<K or want_hi:
                value = J(u,low,high,True)
                for i in range(1,u):
                    value = sub_hi(value,J(u-i,lower[i],upper[i],False))
                upper[u] = value
                assert np.all(lower[u] <= upper[u])
        return lower,upper

    def combine(items):
        out = zero
        for x in items:
            out = add_lo(out,x)
        return out

    # Each half of width > H is classified by the last selected cut
    # strictly inside it. Seed the recurrence with predecessors <= H.
    incoming, terms = {}, []
    for w in range(1,H+1):
        low,high = increments(P_lo[w],P_hi.get(w,P_lo[w]), w+K<=H)
        for u in range(1,K+1):
            if w+u<=H:
                incoming[w,u] = high[u]
            else:
                terms.append(low[u])
    seed = combine(terms)
    log(f"[renewal] seed={seed.sum():.9f} elapsed={time.time()-t_start:.2f}s")

    # For a fixed window c..c+K, subtract by the rightmost previous
    # selected cut in the window to make these first-contact classes disjoint.
    def residuals(c):
        for j in range(K+1):
            r = P_lo[c+j]
            for u in range(1,j+1):
                r = sub_lo(r,incoming[c+j-u,u])
            yield r
    R = {c:list(residuals(c)) for c in range(1,H-K+1)}
    def pair(x,y):
        return 2*Fraction(dot_prod_lo(x,y.T))

    # The last window starts at C. All spans >= H+C+1 use this
    # window, letting their right halves be summed together by linearity.
    C = H-K
    base = S_small_lo
    for s in range(W_MAX+1,H+C+1):
        val,copt = max((sum(pair(r,P_lo[s-c-j]) for j,r in enumerate(R[c])), c)
                       for c in range(max(1,s-H),C+1))
        base += val
        log(f"  span={s} start={copt} weight={float(val):.10f}")
    for j,r in enumerate(R[C]):
        base += sum(pair(r,P_lo[w]) for w in range(H+1-j,H+1))
    left = combine(R[C])
    log(f"  base={float(base):.10f}, H={H}, K={K}")

    # A finite number of iterations of the nonnegative renewal inequality.
    total = seed
    for iteration in range(1,41):
        mass = base + pair(left,total)
        if iteration % 4 == 1 or mass > 1 or iteration == 40:
            log(f"  tail iteration={iteration} mass={float(mass):.11f} elapsed={time.time()-t_start:.2f}s")
        if mass > 1:
            log(f"  exact mass floor at scale 10^12 = {mass * 10**12 // 1}")
            break
        inc,_ = increments(total,total,False)
        total = combine([seed,*inc.values()])
    if mass <= 1:
        raise ArithmeticError("Insufficient certified mass")
    print(json.dumps({"interval":[f"{Q_DEN}/{P_NUM}",UPPER_STR]}))


if __name__ == "__main__":
    main()
