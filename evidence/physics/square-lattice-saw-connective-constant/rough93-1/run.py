#!/usr/bin/env python3
"""Certified Rigorous Enclosure for the Square-Lattice Self-Avoiding Walk Connective Constant mu_2.

Certifies:
    mu_2 in [lo, 2662343/1000000]
where the upper endpoint 2662343/1000000 = 2.662343 is the permitted refereed bound of
Couronne (J. Stat. Phys. 2025, arXiv:2211.16146), and the lower endpoint lo = q/p > 2.631
is proved from first principles by certifying that the total vertex-weighted generating mass
of pairwise-disjoint 1-irreducible column blocks on Z^2 at fugacity z = p/q strictly exceeds 1.

Mathematical Method (Zero External Data, 100% Verified from Lattice Rules):
  1. Small-span exact infinite-height column blocks (w = 1..15):
     - Exact zero-exterior-ray Meet-in-the-Middle (V_0 + V_1 + Catalan gluing G_1, G_2)
       on 2-bit-per-slot balanced non-enclosing Motzkin words of length w + 1.
     - 100% bit-exact scaled integer transfer steps (scale 2^40, explicit max-indegree and
       < 2^51 exactness guards on C bincount + int64 overflow guards) with rigorous finite
       lower bounds and exact integer Perron geometric-tail upper bounds on infinite height
       (w = 1..14 both [lo, hi]; w = 15 lower bound only).
     - Exact multiplier lower bound sum_{w=1}^{15} I_w >= sum_{s=1}^{15} q_{15-s} B_s^-
       verified in exact fractions.Fraction arithmetic (q_k > 0 checked for all k = 0..14).
  2. Multi-column First-3-Cut Union & Multi-Width 3-Cut Renewal (spans s = 16..80):
     - Exact 3-port halves A_w(a, b) (1 <= a, b <= G) via zero-exterior-ray Meet-in-the-Middle
       at middle port R_1 (V_0 x V_0 Hamiltonian cycle gluing G_0 + V_1 x V_1 path gluing G_1),
       converted to 1-irreducible halves P_w(a, b) with adverse-endpoint enclosures [P_w^-, P_w^+].
     - Exact 3-cut -> 3-cut transfer operators B^{(w)}_{33} for w = 1 (closed-form separable
       monotone + all hairpin flips) and w = 2..5 (exact 2-exterior-wire single-path dense row
       transfer matrices, N = 51, 127, 323, 835), converted to 1-irreducible P^{(w)}_{33} and
       C-irreducible I^{(w)}_{33} (w = 1..5).
     - Recursive lower bound P_lb[w] <= P_w for w = 16..70 via pairwise-disjoint rightmost-3-cut
       decomposition P_lb[w] = sum_{u=1}^5 I^{(u)}_{33}(P_lb[w - u]).
     - Exact 6-column shifted first-3-cut union |E_{c0} U ... U E_{c0+5}| = sum_{j=0}^5 2<R_{c0,j}, P_{s-c0-j}^T>
       across spans s = 16..80, certified with Higham Theorem 3.1 nonnegative matmul enclosures
       and final verification TOTAL_MASS_LO > Fraction(1, 1) in exact Fraction arithmetic.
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
Q_DEN = 26311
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
    factor = 1.0 - 2.0 * d * EPS_U
    raw = A_lo @ B_lo
    return np.maximum(0.0, raw * factor - SUBNORM_PAD)


def mm_hi(A_hi, B_hi):
    """Rigorous entrywise upper bound on A @ B for nonnegative 0 <= A <= A_hi, 0 <= B <= B_hi."""
    d = A_hi.shape[1]
    assert d == B_hi.shape[0] and d < (1 << 25)
    # Higham Thm 3.1: fl(AB) >= (1 - gamma_d) AB => AB <= fl(AB) / (1 - gamma_d) <= fl(AB) * (1 + 2*d*u)
    factor = 1.0 + 2.0 * d * EPS_U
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
    vals = (vec_rb[nz] * p + add_r) // q
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    out_t = np.zeros(len(W_target), dtype=np.int64) if W_target is not None else None
    out_m0 = np.zeros(len(W0_target), dtype=np.int64) if W0_target is not None else None

    def emit(tw_raw, vv):
        if len(tw_raw) == 0: return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            np.add.at(out_m0, np.searchsorted(W0_target, tw0), vv)
        else:
            np.add.at(out_t, np.searchsorted(W_target, tw_raw), vv)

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
        np.add.at(out_m0, np.searchsorted(W0_target, base0[m3]), vals[m3])
    return out_t, out_m0


def attach_R_lastcol_int(vec_in, W_in, w, p, q, round_up, mode, W_out):
    L = w + 1
    nz = np.flatnonzero(vec_in != 0)
    ws = W_in[nz]
    add_r = (q - 1) if round_up else 0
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
        if np.any(m): np.add.at(out2, np.searchsorted(rb2_w, base[m] | (np.int64(3) << (2 * (w - 1)))), vals[m])
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(ws[m], w - 1, -1, L)
            np.add.at(out2, np.searchsorted(rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))), vals[m])
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(ws[m], w, -1, L)
            np.add.at(out2, np.searchsorted(rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))), vals[m])
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m): np.add.at(out0, np.searchsorted(rb0_w, base[m]), vals[m])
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
        np.add.at(out, np.searchsorted(W_out, tw), sub_v)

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
            s_add = np.bincount(idx, weights=vv, minlength=len(W0_target)) * (1.0 + 16.0 * EPS_U)
            out_m0[:] = add_hi(out_m0, s_add)
        else:
            idx = np.searchsorted(W_target, tw_raw)
            s_add = np.bincount(idx, weights=vv, minlength=len(W_target)) * (1.0 + 16.0 * EPS_U)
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
        s_add = np.bincount(idx, weights=vals[m3], minlength=len(W0_target)) * (1.0 + 16.0 * EPS_U)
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
        s_add = np.bincount(idx, weights=vv, minlength=len(target_w)) * (1.0 + 16.0 * EPS_U)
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
        b_same_int = int(np.sum(vs_r_i[m_mrg]))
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
                np.add.at(X_i, (np.searchsorted(P2_v2[k], p2_a[i2]), np.searchsorted(u_masks, m2_a[i2])), g2_vi[i2])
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
                    X = (np.bincount(flat, weights=g2_vf[i2], minlength=n_p2 * n_m) * (1.0 + 16.0 * EPS_U)).reshape(n_p2, n_m)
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
        b_same_int = int(np.sum(vs_r_i[m_mrg]))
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
                np.add.at(X_i, (np.searchsorted(P2_v2[k], p2_a[i2]), np.searchsorted(u_masks, m2_a[i2])), g2_vi[i2])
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
                X = (np.bincount(flat, weights=g2_vf[i2], minlength=n_p2 * n_m) * (1.0 + 16.0 * EPS_U)).reshape(n_p2, n_m)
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
# PART 2: RIGOROUS 3-CUT -> 3-CUT OPERATORS B^{(w)}_{33} (w = 1..5)
# ==============================================================================

def precompute_sum_y_tables(G, p, q):
    """Precompute exact float64 [lo, hi] tables for sum_{y=L}^{R} (p/q)^(1+|y|) over -2G-5 <= L, R <= 2G+5."""
    OFF = 2 * G + 5
    zf = Fraction(p, q)
    sz = 2 * OFF + 1
    S_lo = np.zeros((sz, sz), dtype=np.float64)
    S_hi = np.zeros((sz, sz), dtype=np.float64)
    zp_lo, zp_hi = zpow_enclosures(p, q, OFF + 2)
    t_lo = zp_lo[1 + np.abs(np.arange(-OFF, OFF + 1))]
    t_hi = zp_hi[1 + np.abs(np.arange(-OFF, OFF + 1))]
    for i in range(sz):
        c_lo = np.cumsum(t_lo[i:])
        c_hi = np.cumsum(t_hi[i:])
        cnt = np.arange(1, sz - i + 1, dtype=np.float64)
        S_lo[i, i:] = np.maximum(0.0, c_lo * (1.0 - 2.0 * cnt * EPS_U) - SUBNORM_PAD)
        S_hi[i, i:] = c_hi * (1.0 + 2.0 * cnt * EPS_U) + SUBNORM_PAD
    # Precompute exact M_T[bp-1, a-1] = z*(1+z-z^min(a,bp))/(1-z) in Fraction!
    M_T_lo = np.zeros((G, G), dtype=np.float64)
    M_T_hi = np.zeros((G, G), dtype=np.float64)
    for m_k in range(1, G + 1):
        val = zf * (1 + zf - (zf ** m_k)) / (1 - zf)
        fv = float(val)
        fl = fv
        while Fraction(fl) > val: fl = float(np.nextafter(fl, 0.0))
        fh = fv
        while Fraction(fh) < val: fh = float(np.nextafter(fh, np.inf))
        M_T_lo[m_k - 1, m_k - 1:] = fl; M_T_lo[m_k - 1:, m_k - 1] = fl
        M_T_hi[m_k - 1, m_k - 1:] = fh; M_T_hi[m_k - 1:, m_k - 1] = fh
    return OFF, S_lo, S_hi, M_T_lo, M_T_hi


def apply_T1_full_rig(mat_T, G, round_up, zpow_lo, zpow_hi, t1_tables):
    """Rigorous lower/upper bound on EXACT FULL 1-column 3-cut operator M^{(1)}_{33}(mat_T)."""
    mm = mm_hi if round_up else mm_lo
    a_fn = add_hi if round_up else add_lo
    sm = scalar_mul_hi if round_up else scalar_mul_lo
    zp = zpow_hi if round_up else zpow_lo
    OFF, S_lo, S_hi, M_T_lo, M_T_hi = t1_tables
    S_tab = S_hi if round_up else S_lo
    M_T = M_T_hi if round_up else M_T_lo

    a_idx = np.arange(1, G + 1)
    out_T = np.zeros((G, G), dtype=np.float64)
    out_B = np.zeros((G, G), dtype=np.float64)

    # 1. Monotone T -> T
    for v in range(-(G - 1), G):
        a_lo = max(1, 1 - v); ap_lo = max(1, v + 1)
        b_lo = max(1, v + 1); bp_lo = max(1, 1 - v)
        if a_lo > G or ap_lo > G or b_lo > G or bp_lo > G:
            continue
        aa = np.arange(a_lo, G + 1)[None, :]; aap = np.arange(ap_lo, G + 1)[:, None]
        Lv = zp[np.abs(aa + v - aap)]
        bb = np.arange(b_lo, G + 1)[None, :]; bbp = np.arange(bp_lo, G + 1)[:, None]
        Rv = zp[np.abs(bbp - bb + v)]
        sub = mat_T[a_lo - 1:, b_lo - 1:]
        prod = mm(mm(Lv, sub), Rv.T)
        out_T[ap_lo - 1:, bp_lo - 1:] = a_fn(out_T[ap_lo - 1:, bp_lo - 1:], sm(zp[3 + abs(v)], prod))

    def lookup_sum_y(lo_m, hi_m):
        valid = lo_m <= hi_m
        li = np.where(valid, lo_m + OFF, 0)
        hi = np.where(valid, hi_m + OFF, 0)
        return np.where(valid, S_tab[li, hi], 0.0)

    # Term 3: Hairpin T -> T
    zb1 = zp[2:G + 2]
    wb_a = mm(mat_T, zb1.reshape(G, 1)).ravel()
    v_bp = mm(M_T, wb_a.reshape(G, 1)).ravel()
    out_T = a_fn(out_T, mm(zb1.reshape(G, 1), v_bp.reshape(1, G)))

    # Term 2a: Hairpin T -> B (below a)
    aa = a_idx[None, :]; bbp = a_idx[:, None]
    for ap in range(1, G + 1):
        lo_m = np.full((G, G), 1 - ap, dtype=np.int32)
        hi_m = aa - 1 - ap - bbp
        S2a = lookup_sum_y(lo_m, hi_m)
        vec_bp = mm(S2a, wb_a.reshape(G, 1)).ravel()
        term = (zb1 * vec_bp) * ((1.0 + 2.0 * EPS_U) if round_up else (1.0 - 2.0 * EPS_U))
        if round_up: term = term + SUBNORM_PAD
        else: term = np.maximum(0.0, term - SUBNORM_PAD)
        out_B[ap - 1, :] = a_fn(out_B[ap - 1, :], term)

    # Term 2b: Hairpin T -> B (above a+b)
    A_grid = a_idx[:, None]; B_grid = a_idx[None, :]
    M_z = (mat_T * zb1[None, :]) * ((1.0 + 2.0 * EPS_U) if round_up else (1.0 - 2.0 * EPS_U))
    if round_up: M_z = M_z + SUBNORM_PAD
    else: M_z = np.maximum(0.0, M_z - SUBNORM_PAD)
    for ap in range(1, G + 1):
        S2b = lookup_sum_y(A_grid + B_grid + 1 - ap, A_grid - 1)
        c_ap = dot_prod_hi(M_z, S2b) if round_up else dot_prod_lo(M_z, S2b)
        out_B[ap - 1, :] = a_fn(out_B[ap - 1, :], sm(c_ap, zb1))

    return a_fn(out_T, out_B.T)


EMPTY_B = -10
OPEN_L_B = -1
OPEN_R_B = -2


def build_B33_engine_exact(w, p, q):
    """Build all 16 single-row dense matrices for B^{(w)}_{33} in EXACT Fraction arithmetic first,
    then enclose every entry cleanly into (mats_lo, mats_hi)!"""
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

        cur = {(tuple(st0), mrg): Fraction(1, 1)}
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
                            nxt[key] = nxt.get(key, Fraction(0, 1)) + wt
                            continue
                        nwt = wt * zf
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
                        nxt[key] = nxt.get(key, Fraction(0, 1)) + nwt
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
            out[key] = out.get(key, Fraction(0, 1)) + wt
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

    N = len(slist)
    mats_lo = {}; mats_hi = {}
    for op in ops_all:
        # Accumulate exact Fractions per (v, u) first, then convert to exact float64 [lo, hi]!
        acc = {}
        for u, v, wt in raw_edges[op]:
            acc[(v, u)] = acc.get((v, u), Fraction(0, 1)) + wt
        M_lo = np.zeros((N, N), dtype=np.float64)
        M_hi = np.zeros((N, N), dtype=np.float64)
        for (v, u), val in acc.items():
            fv = float(val)
            fl = fv
            while Fraction(fl) > val: fl = float(np.nextafter(fl, 0.0))
            fh = fv
            while Fraction(fh) < val: fh = float(np.nextafter(fh, np.inf))
            M_lo[v, u] = fl; M_hi[v, u] = fh
        mats_lo[op] = M_lo; mats_hi[op] = M_hi

    log(f"  [B33 w={w}] Built exact rational row matrices: N={N} states ({time.time()-t0:.2f}s)")
    return mats_lo, mats_hi, smap[INIT], smap[DONE], N


def _bfs_reach(T_mat, seeds):
    """Exact algebraic reachable state indices from seeds under exact nonzero pattern of T_mat."""
    vis = set(int(x) for x in seeds)
    q_l = list(vis)
    while q_l:
        u = q_l.pop()
        for v in np.flatnonzero(T_mat[:, u] > 0.0):
            iv = int(v)
            if iv not in vis:
                vis.add(iv)
                q_l.append(iv)
    return np.array(sorted(vis), dtype=np.int32)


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


def precompute_B33_steady(mats, init_id, done_id, N, G, round_up):
    """Precompute X-independent BFS supports and steady-state bottom/top vectors once per width w."""
    mm = mm_hi if round_up else mm_lo
    T_mid = mats[('none', 'none')]
    T_init = T_mid.copy(); T_init[init_id, init_id] = 0.0
    T_fin = T_mid.copy(); T_fin[done_id, done_id] = 0.0

    r_init = _bfs_reach(T_init, [init_id])
    s_on = _bfs_reach(T_mid, np.flatnonzero(np.any(mats[('on', 'none')][:, r_init] > 0.0, axis=1)))
    s_off = _bfs_reach(T_mid, np.flatnonzero(np.any(mats[('off', 'none')][:, s_on] > 0.0, axis=1)))
    r_post_inf = _bfs_reach(T_mid, np.flatnonzero(np.any(mats[('openL', 'none')][:, s_off] > 0.0, axis=1)))

    r_fin = _bfs_reach(T_fin.T, [done_id])
    b_op = _bfs_reach(T_mid.T, np.flatnonzero(np.any(mats[('openL', 'none')][r_fin, :] > 0.0, axis=0)))
    b_off = _bfs_reach(T_mid.T, np.flatnonzero(np.any(mats[('off', 'none')][b_op, :] > 0.0, axis=0)))
    r_pre_top = _bfs_reach(T_mid.T, np.flatnonzero(np.any(mats[('on', 'none')][b_off, :] > 0.0, axis=0)))

    e_init = np.zeros(N, dtype=np.float64); e_init[init_id] = 1.0
    pre_inf = geom_series_rig(T_init, e_init, 50, round_up, "pre_inf", reach=r_init)
    L0_inf = np.zeros((G, N), dtype=np.float64)
    v = mm(mats[('on', 'none')], pre_inf.reshape(N, 1)).ravel()
    for d in range(G):
        L0_inf[d] = v
        if d + 1 < G:
            v = mm(T_mid, v.reshape(N, 1)).ravel()
    L0_off = mm(L0_inf, mats[('off', 'none')].T)

    e_done = np.zeros(N, dtype=np.float64); e_done[done_id] = 1.0
    post_top = geom_series_rig(T_fin.T, e_done, 50, round_up, "post_top", reach=r_fin)
    L1_top = np.zeros((G, N), dtype=np.float64)
    v = mm(mats[('openL', 'none')].T, post_top.reshape(N, 1)).ravel()
    for r in range(G):
        L1_top[r] = v
        if r + 1 < G:
            v = mm(T_mid.T, v.reshape(N, 1)).ravel()
    L1_off = mm(L1_top, mats[('off', 'none')])
    return (r_post_inf, r_pre_top, pre_inf, L0_inf, L0_off, post_top, L1_top, L1_off)


def apply_B33_rig(mats, init_id, done_id, N, X, G, kind, round_up, steady=None):
    """Rigorous lower/upper bound on B^{(w)}_{33}(X) using Higham Theorem 3.1 + certified Neumann tails!"""
    mm = mm_hi if round_up else mm_lo
    a_fn = add_hi if round_up else add_lo

    R0_op, R1_op, R2_op = ('openR', 'on', 'off') if kind == 'TT' else ('on', 'off', 'openR')
    T_mid = mats[('none', 'none')]
    if steady is None:
        steady = precompute_B33_steady(mats, init_id, done_id, N, G, round_up)
    r_post_inf, r_pre_top, pre_inf, L0_inf, L0_off, post_top, L1_top, L1_off = steady

    def step_fwd(pre, L0, L1, post, r_op):
        M_n = mats[('none', r_op)]
        M_on = mats[('on', r_op)]
        M_off = mats[('off', r_op)]
        M_op = mats[('openL', r_op)]

        n_pre = mm(M_n, pre.reshape(N, 1)).ravel()
        n_L0 = np.zeros_like(L0)
        n_L0[0] = mm(M_on, pre.reshape(N, 1)).ravel()
        if G > 1:
            n_L0[1:] = mm(L0[:-1], M_n.T)
        after_L1 = mm(L0, M_off.T)
        n_L1 = mm(X.T, after_L1)
        if G > 1:
            n_L1[:-1] = a_fn(n_L1[:-1], mm(L1[1:], M_n.T))
        n_post = a_fn(mm(M_n, post.reshape(N, 1)).ravel(), mm(M_op, L1[0].reshape(N, 1)).ravel())
        return n_pre, n_L0, n_L1, n_post

    def step_bwd(pre, L0, L1, post, r_op):
        M_n = mats[('none', r_op)]
        M_on = mats[('on', r_op)]
        M_off = mats[('off', r_op)]
        M_op = mats[('openL', r_op)]

        b_pre = a_fn(mm(M_n.T, pre.reshape(N, 1)).ravel(), mm(M_on.T, L0[0].reshape(N, 1)).ravel())
        b_L0 = mm(mm(X, L1), M_off)
        if G > 1:
            b_L0[:-1] = a_fn(b_L0[:-1], mm(L0[1:], M_n))
        b_L1 = np.zeros_like(L1)
        b_L1[0] = mm(M_op.T, post.reshape(N, 1)).ravel()
        if G > 1:
            b_L1[1:] = mm(L1[:-1], M_n)
        b_post = mm(M_n.T, post.reshape(N, 1)).ravel()
        return b_pre, b_L0, b_L1, b_post

    # 1. Bottom infinite steady state (X-dependent part only!)
    W_inj = mm(X.T, L0_off)
    cur_l1 = np.zeros((G, N), dtype=np.float64)
    for _ in range(G):
        nxt_l1 = W_inj.copy()
        if G > 1:
            nxt_l1[:-1] = a_fn(nxt_l1[:-1], mm(cur_l1[1:], T_mid.T))
        cur_l1 = nxt_l1
    L1_inf = cur_l1
    p_inj = mm(mats[('openL', 'none')], L1_inf[0].reshape(N, 1)).ravel()
    post_inf = geom_series_rig(T_mid, p_inj, 90, round_up, "post_inf", reach=r_post_inf)

    # 2. Top infinite adjoint steady state (X-dependent part only!)
    W_bwd = mm(X, L1_off)
    cur_l0 = np.zeros((G, N), dtype=np.float64)
    for _ in range(G):
        nxt_l0 = W_bwd.copy()
        if G > 1:
            nxt_l0[:-1] = a_fn(nxt_l0[:-1], mm(cur_l0[1:], T_mid))
        cur_l0 = nxt_l0
    L0_top = cur_l0
    q_inj = mm(mats[('on', 'none')].T, L0_top[0].reshape(N, 1)).ravel()
    pre_top = geom_series_rig(T_mid.T, q_inj, 90, round_up, "pre_top", reach=r_pre_top)

    # 3. Forward sweep a' = 1..G
    c_pre, c_L0, c_L1, c_post = step_fwd(pre_inf, L0_inf, L1_inf, post_inf, R0_op)
    dim_tot = (2 + 2 * G) * N
    U = np.zeros((G, dim_tot), dtype=np.float64)
    for ap in range(1, G + 1):
        u_pre, u_L0, u_L1, u_post = step_fwd(c_pre, c_L0, c_L1, c_post, R1_op)
        U[ap - 1] = np.concatenate([u_pre, u_L0.ravel(), u_L1.ravel(), u_post])
        if ap < G:
            c_pre, c_L0, c_L1, c_post = step_fwd(c_pre, c_L0, c_L1, c_post, 'none')

    # 4. Backward sweep b' = 1..G
    d_pre, d_L0, d_L1, d_post = step_bwd(pre_top, L0_top, L1_top, post_top, R2_op)
    V = np.zeros((G, dim_tot), dtype=np.float64)
    for bp in range(1, G + 1):
        V[bp - 1] = np.concatenate([d_pre, d_L0.ravel(), d_L1.ravel(), d_post])
        if bp < G:
            d_pre, d_L0, d_L1, d_post = step_bwd(d_pre, d_L0, d_L1, d_post, 'none')

    return mm(U, V.T)


# ==============================================================================
# MAIN CERTIFICATION PIPELINE
# ==============================================================================

def main():
    t_start = time.time()
    log(f"=== Square-Lattice SAW Certified Lower Bound: z = {P_NUM}/{Q_DEN} (mu_lo = {Q_DEN/P_NUM:.6f}), W={W_MAX}, G={G_MAX} ===")

    zpow_lo, zpow_hi = zpow_enclosures(P_NUM, Q_DEN, 3 * G_MAX + 15)
    t1_tables = precompute_sum_y_tables(G_MAX, P_NUM, Q_DEN)
    G1, P1, G0, P0, G2, P2_v2, P2_v0 = build_all_gluing_matrices(7)
    log(f"[Init] Built exact Catalan gluing matrices ({time.time()-t_start:.2f}s)")

    # 1. Build exact B33 engines for w = 2..5 + precompute X-independent steady states once!
    eng = {}
    steady_lo, steady_hi = {}, {}
    for w in (2, 3, 4, 5):
        mlo, mhi, iid, did, Nw = build_B33_engine_exact(w, P_NUM, Q_DEN)
        eng[w] = (mlo, mhi, iid, did, Nw)
        steady_lo[w] = precompute_B33_steady(mlo, iid, did, Nw, G_MAX, False)
        steady_hi[w] = precompute_B33_steady(mhi, iid, did, Nw, G_MAX, True)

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

    # 4. Certified 1-irreducible 3->3 operators P^{(w)}_{33} (lower AND upper!) for w = 1..5
    def apply_P33_lo(w, X_lo, X_hi):
        if w == 1:
            return apply_T1_full_rig(X_lo, G_MAX, False, zpow_lo, zpow_hi, t1_tables)
        mlo, _, iid, did, Nw = eng[w]
        Y_TT = apply_B33_rig(mlo, iid, did, Nw, X_lo, G_MAX, 'TT', False, steady=steady_lo[w])
        Y_TB = apply_B33_rig(mlo, iid, did, Nw, X_lo, G_MAX, 'TB', False, steady=steady_lo[w])
        Y_lo = add_lo(Y_TT, Y_TB.T)
        sub_h = np.zeros((G_MAX, G_MAX), dtype=np.float64)
        for k in range(1, w):
            sv_hi = dot_prod_hi(P_hi[k].T, X_hi)
            sub_h = add_hi(sub_h, scalar_mul_hi(2.0 * sv_hi, A_hi[w - k]))
        return sub_lo(Y_lo, sub_h)

    def apply_P33_hi(w, X_lo, X_hi):
        if w == 1:
            return apply_T1_full_rig(X_hi, G_MAX, True, zpow_lo, zpow_hi, t1_tables)
        _, mhi, iid, did, Nw = eng[w]
        Y_TT = apply_B33_rig(mhi, iid, did, Nw, X_hi, G_MAX, 'TT', True, steady=steady_hi[w])
        Y_TB = apply_B33_rig(mhi, iid, did, Nw, X_hi, G_MAX, 'TB', True, steady=steady_hi[w])
        Y_hi = add_hi(Y_TT, Y_TB.T)
        sub_l = np.zeros((G_MAX, G_MAX), dtype=np.float64)
        for k in range(1, w):
            sv_lo = dot_prod_lo(P_lo[k].T, X_lo)
            sub_l = add_lo(sub_l, scalar_mul_lo(2.0 * sv_lo, A_lo[w - k]))
        return sub_hi(Y_hi, sub_l)

    def apply_I33_lo_hi(X_lo, X_hi, max_u=5):
        ilo, ihi = {}, {}
        ilo[1] = apply_P33_lo(1, X_lo, X_hi)
        ihi[1] = apply_P33_hi(1, X_lo, X_hi)
        for u in range(2, max_u + 1):
            sub_h = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            sub_l = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for k in range(1, u):
                sub_h = add_hi(sub_h, apply_P33_hi(u - k, ilo[k], ihi[k]))
                if u < max_u:
                    sub_l = add_lo(sub_l, apply_P33_lo(u - k, ilo[k], ihi[k]))
            ilo[u] = sub_lo(apply_P33_lo(u, X_lo, X_hi), sub_h)
            if u < max_u:
                ihi[u] = sub_hi(apply_P33_hi(u, X_lo, X_hi), sub_l)
        return ilo

    # 5. Compute recursive certified lower bounds P_lb[w] <= P_w for w = 15..58 via I^{(1..5)}_{33}!
    t_c = time.time()
    W_P_EXACT = W_MAX - 1
    P_lb = {w: P_lo[w].copy() for w in range(1, W_P_EXACT + 1)}
    I_cache = {}
    for w in range(W_P_EXACT - 4, W_P_EXACT + 1):
        I_cache[w] = apply_I33_lo_hi(P_lb[w], P_lb[w], max_u=5)
    for u in range(1, 6):
        log(f"  [I33 u={u}] sum(I^({u})(P_{W_P_EXACT})) >= {np.sum(I_cache[W_P_EXACT][u]):.6f}")

    W_EXT = 58
    for w in range(W_P_EXACT + 1, W_EXT + 1):
        acc = I_cache[w - 1][1]
        for u in range(2, 6):
            acc = add_lo(acc, I_cache[w - u][u])
        P_lb[w] = acc
        if w < W_EXT:
            max_u = 5 if w <= 22 else (4 if w <= 30 else 3)
            I_cache[w] = apply_I33_lo_hi(P_lb[w], P_lb[w], max_u=max_u)
            for u_z in range(max_u + 1, 6):
                I_cache[w][u_z] = np.zeros((G_MAX, G_MAX), dtype=np.float64)
    log(f"[Stage 2] Certified recursive P_lb[{W_P_EXACT+1}..{W_EXT}] (sum(P_lb[15])={np.sum(P_lb[15]):.6f}) ({time.time()-t_c:.2f}s)")

    # 6. Compute certified 6-column shifted first-3-cut residuals R_{c0, 0..5}^- for c0 = 1..9!
    #    (c0 + 5 <= 14 uses P_lo[1..14]; c0 + 4 <= 13 uses P_hi[1..13]!)
    t_u = time.time()
    C0_MAX = W_P_EXACT - 5  # 9
    R_lo_cache = {}
    for c0 in range(1, C0_MAX + 1):
        R_lo = {0: P_lo[c0].copy()}
        R_hi = {0: P_hi[c0].copy()}
        for j in range(1, 6):
            sub_h = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            sub_l = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for u in range(1, j + 1):
                sub_h = add_hi(sub_h, apply_P33_hi(u, R_lo[j - u], R_hi[j - u]))
                if j < 5:
                    sub_l = add_lo(sub_l, apply_P33_lo(u, R_lo[j - u], R_hi[j - u]))
            R_lo[j] = sub_lo(P_lo[c0 + j], sub_h)
            if j < 5:
                R_hi[j] = sub_hi(P_hi[c0 + j], sub_l)
        R_lo_cache[c0] = R_lo
    log(f"[Stage 3] Certified R_lo[1..{C0_MAX}] (UNION-6) ({time.time()-t_u:.2f}s)")

    # 7. Accumulate certified disjoint lower bounds across s = 16..84 in EXACT Fraction arithmetic!
    S_large_lo = Fraction(0, 1)
    S_seam_disp = Fraction(0, 1)
    for s in range(W_MAX + 1, W_EXT + C0_MAX + 1):
        best_val = Fraction(0, 1)
        best_c0 = -1
        for c0 in range(1, C0_MAX + 1):
            if s - c0 > W_EXT or s - c0 - 5 < 1:
                continue
            Rc = R_lo_cache[c0]
            val = Fraction(0, 1)
            for j in range(6):
                term_f = dot_prod_lo(Rc[j], P_lb[s - c0 - j].T)
                val += 2 * Fraction(term_f)
            if val > best_val:
                best_val = val
                best_c0 = c0
        S_large_lo += best_val
        if s <= 30:
            S_seam_disp += best_val
            log(f"  [s={s:2d}] best c0={best_c0:2d} (U6): +{float(best_val):.9f} | cum={float(S_small_lo + S_large_lo):.9f}")

    TOTAL_LO = S_small_lo + S_large_lo
    log(f"[DONE ({time.time()-t_start:.2f}s)]")
    log(f"  S_small (1..15)  >= {float(S_small_lo):.10f}")
    log(f"  S_seam  (16..30) >= {float(S_seam_disp):.10f}")
    log(f"  S_corr  (31..{W_EXT + C0_MAX}) >= {float(S_large_lo - S_seam_disp):.10f}")
    log(f"  TOTAL_MASS_LO    >= {float(TOTAL_LO):.10f} (excess = {float(TOTAL_LO - 1):+.10f})")

    if not (TOTAL_LO > Fraction(1, 1)):
        raise RuntimeError(f"Certification FAILED: TOTAL_MASS_LO = {float(TOTAL_LO):.10f} <= 1")

    lo_str = f"{Q_DEN}/{P_NUM}"
    print(json.dumps({"interval": [lo_str, UPPER_STR]}))


if __name__ == "__main__":
    main()
