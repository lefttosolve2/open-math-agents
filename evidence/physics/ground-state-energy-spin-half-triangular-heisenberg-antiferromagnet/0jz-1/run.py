#!/usr/bin/env python3
"""Certified enclosure of the ground-state energy per site e_0 of the spin-1/2
Heisenberg antiferromagnet on the triangular lattice.

Lower bound (e_0 >= -0.610418):
  We construct a Hermitian, SU(2)-invariant cluster operator H_C on the 12-site
  truncated triangle (side 5 minus the 3 corners) containing all 2-spin pair terms
  S_i . S_j and all disjoint nearest-neighbour 4-spin terms (S_i . S_j)(S_k . S_l),
  with exact rational weights (denominator 10^6). We verify in exact Fraction
  arithmetic that:
    - for each of the 3 nearest-neighbour displacements, the weights sum to 1;
    - for every non-nearest-neighbour pair displacement, the weights sum to 0;
    - for every 4-spin translation equivalence class, the weights sum to 0.
  Hence sum_{r in Lambda_L} T_r H_C = H_L identically on every periodic L x L
  triangular lattice (L >= 5), so e_0 >= lambda_min(H_C). By SU(2) invariance and
  even N = 12, every irrep contains an S^z = 0 state, so lambda_min(H_C) equals the
  minimum eigenvalue in the 924-dimensional S^z = 0 sector. We assemble 16 * 10^6 * H_C
  in exact int64 arithmetic and certify H_C - lambda_0 I = L L^T - E >= -||E||_inf I
  via Cholesky factorization with Higham's (2002, Theorem 3.5) IEEE-754 error bound.

Upper bound (e_0 <= -0.486864):
  The open 5 x 4 parallelogram (N = 20 sites, 43 bonds) tiles the triangular lattice.
  Taking a product of independently SU(2)-averaged copies of any S^z = 0 state psi
  gives zero energy on all inter-cluster bonds and exact energy <psi|H_open|psi> /
  (20 <psi|psi>) per site. We find a variational state via Lanczos, round it to
  integers (|psi_i| <= 10^5), and evaluate the Rayleigh quotient in exact integer
  arithmetic.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
import sys
import mpmath as mp
import numpy as np

NN_DIRS = {(1, 0), (0, 1), (1, -1)}
DIRS = ((1, 0), (0, 1), (1, -1))

# Exact integer numerators (denominator W_DEN = 10^6) for the 153 free dual weights
# on the 12-site truncated triangle (obtained offline via L-BFGS-B; rigor comes solely
# from the exact translation-sum checks and certified Cholesky verification below).
W_DEN = 10**6
W_FREE_INT = [
    62243, 63418, 148199, 215313, 144685, 152734, 150859, -20871, 11174, 9130,
    2337, 15854, -15936, 4025, -16566, 73231, 154793, 148333, 148430, 215885,
    65207, 149951, 147275, 156871, 75180, 60879, 215286, 148488, 69696, -14505,
    17026, -13968, 4795, 3462, -6829, -2635, 11336, 11647, 13733, 8319, 14077,
    -18173, 12222, 1043, -21011, -5302, -4822, 5215, -3163, -13161, -13254,
    -10782, 17340, -38733, 2654, -3033, -1527, -844, 2432, -30871, 15360,
    -10499, -9182, 685, -4544, 36204, 2688, -41622, 11140, 3789, 38352, -5384,
    -39634, 1204, -7877, 173, 9501, 789, 13131, 19870, 10149, -39365, 18484,
    -34028, 12266, 12527, -9008, 4023, 18295, 20500, 23044, 8575, 16865, -33200,
    10213, 9357, 22231, 17405, 12220, -36601, 1136, -7930, -7188, 12744, 3882,
    10138, 16126, -9882, 13595, 23335, -3997, -32780, 6258, 16881, 16082,
    -35439, 33925, 5058, -6153, 6616, 6124, 7582, -35496, 15487, 12804, 13747,
    -2367, -37463, -9901, 25850, 25470, 10142, 5928, -31917, 17625, 8046,
    -7505, 5371, 15273, -2172, 1892, 6852, 31642, -37281, 20461, -1284, -4246,
    22279, 5225, -3641, 16169, -11991, -40891,
]


def canonical_disp(p, q):
    dx, dy = q[0] - p[0], q[1] - p[1]
    if dx < 0 or (dx == 0 and dy < 0):
        dx, dy = -dx, -dy
    return (dx, dy)


def canonical_quad(p1, p2, p3, p4):
    e1 = tuple(sorted([p1, p2]))
    e2 = tuple(sorted([p3, p4]))
    cands = []
    for a, b in ((e1, e2), (e2, e1)):
        ox, oy = a[0]
        sa = ((0, 0), (a[1][0] - ox, a[1][1] - oy))
        sb = ((b[0][0] - ox, b[0][1] - oy), (b[1][0] - ox, b[1][1] - oy))
        cands.append((sa, sb))
    return min(cands)


def certify_lower_bound():
    """Return an mpmath.iv lower bound (as mpmath.mpf) on e_0 via 12-site dual certificate."""
    sites = [
        (x, y)
        for x in range(5)
        for y in range(5 - x)
        if (x, y) not in {(0, 0), (4, 0), (0, 4)}
    ]
    n = len(sites)
    assert n == 12

    by_disp = defaultdict(list)
    nn_edges = []
    for i in range(n):
        for j in range(i + 1, n):
            disp = canonical_disp(sites[i], sites[j])
            by_disp[disp].append((i, j))
            if disp in NN_DIRS:
                nn_edges.append((i, j))

    pair_groups = []
    pair_targets = []
    for disp, plist in sorted(by_disp.items()):
        if disp in NN_DIRS:
            pair_groups.append((disp, plist))
            pair_targets.append(W_DEN)
        elif len(plist) >= 2:
            pair_groups.append((disp, plist))
            pair_targets.append(0)

    by_quad = defaultdict(list)
    for a in range(len(nn_edges)):
        i, j = nn_edges[a]
        for b in range(a + 1, len(nn_edges)):
            k, l = nn_edges[b]
            if len({i, j, k, l}) == 4:
                qkey = canonical_quad(sites[i], sites[j], sites[k], sites[l])
                by_quad[qkey].append(((i, j), (k, l)))

    quad_groups = []
    for qkey, qlist in sorted(by_quad.items()):
        if len(qlist) >= 2:
            quad_groups.append((qkey, qlist))

    # Unpack exact integer weights and verify translation-sum identities in exact Fraction
    pair_weights = []
    pos = 0
    for (disp, plist), tgt in zip(pair_groups, pair_targets):
        m = len(plist) - 1
        ws = list(W_FREE_INT[pos : pos + m])
        pos += m
        ws.append(tgt - sum(ws))
        assert sum(Fraction(w, W_DEN) for w in ws) == Fraction(tgt, W_DEN)
        for e, w in zip(plist, ws):
            pair_weights.append((e, w))

    quad_weights = []
    for qkey, qlist in quad_groups:
        m = len(qlist) - 1
        ws = list(W_FREE_INT[pos : pos + m])
        pos += m
        ws.append(-sum(ws))
        assert sum(Fraction(w, W_DEN) for w in ws) == Fraction(0)
        for q, w in zip(qlist, ws):
            quad_weights.append((q, w))

    assert pos == len(W_FREE_INT)

    # Verify explicitly that all 3 NN directions are covered with sum = 1
    covered_nn = {disp for (disp, _), tgt in zip(pair_groups, pair_targets) if tgt == W_DEN}
    assert covered_nn == NN_DIRS

    # Build S^z = 0 basis (dim = C(12, 6) = 924)
    states = [sum(1 << b for b in comb) for comb in combinations(range(n), n // 2)]
    idx = {s: i for i, s in enumerate(states)}
    dim = len(states)
    assert dim == 924

    # Assemble 16 * W_DEN * H_C in exact int64 arithmetic (zero rounding error!)
    scale_H = 16 * W_DEN
    H_int = np.zeros((dim, dim), dtype=np.int64)

    for (i, j), w in pair_weights:
        if w == 0:
            continue
        bi, bj = 1 << i, 1 << j
        bij = bi | bj
        for k, s in enumerate(states):
            if ((s & bi) != 0) == ((s & bj) != 0):
                H_int[k, k] += 4 * w
            else:
                H_int[k, k] -= 4 * w
                H_int[k, idx[s ^ bij]] += 8 * w

    for ((i1, j1), (i2, j2)), w in quad_weights:
        if w == 0:
            continue
        b1i, b1j = 1 << i1, 1 << j1
        b2i, b2j = 1 << i2, 1 << j2
        b1, b2 = b1i | b1j, b2i | b2j
        b12 = b1 | b2
        for k, s in enumerate(states):
            s1 = ((s & b1i) != 0) == ((s & b1j) != 0)
            s2 = ((s & b2i) != 0) == ((s & b2j) != 0)
            a1 = 1 if s1 else -1
            a2 = 1 if s2 else -1
            H_int[k, k] += a1 * a2 * w
            if not s1:
                H_int[k, idx[s ^ b1]] += 2 * a2 * w
            if not s2:
                H_int[k, idx[s ^ b2]] += 2 * a1 * w
            if (not s1) and (not s2):
                H_int[k, idx[s ^ b12]] += 4 * w

    # Verify exact symmetry
    assert np.array_equal(H_int, H_int.T)

    # Shift lambda_0 = -610418 / 10^6 (exact rational, integer multiple of 1 / scale_H)
    lam0_num = -610418
    lam0_den = 10**6
    lam0_scaled = lam0_num * (scale_H // lam0_den)
    M_int = H_int.copy()
    M_int[np.arange(dim), np.arange(dim)] -= lam0_scaled

    # Convert to float64; each entry of M_float has exact relative error <= u = 2^-53
    M_float = M_int.astype(np.float64) / float(scale_H)

    # Untrusted float64 Cholesky factor L
    L = np.linalg.cholesky(M_float)

    # Rigorous infinity-norm bound on E = L @ L.T - M using Higham (2002, Theorem 3.5)
    R = L @ L.T - M_float
    r_inf = float(np.max(np.sum(np.abs(R), axis=1)))
    abs_L = np.abs(L)
    p_inf = float(np.max(abs_L @ (abs_L.T @ np.ones(dim, dtype=np.float64))))
    m_inf = float(np.max(np.sum(np.abs(M_float), axis=1)))

    # Evaluate final error bound in 50-digit interval arithmetic (mpmath.iv)
    u = mp.iv.mpf(2) ** (-53)
    gamma_n = (dim * u) / (1 - dim * u)
    # Factor (1 + 2*gamma_n) bounds row-sum rounding; 2*u*(p_inf + m_inf) bounds R subtraction;
    # 2*u*m_inf bounds M_float conversion from exact M_int / scale_H.
    err_iv = (
        (1 + 2 * gamma_n) * mp.iv.mpf(r_inf)
        + (1 + 2 * gamma_n) * gamma_n * mp.iv.mpf(p_inf)
        + 2 * u * (mp.iv.mpf(p_inf) + 2 * mp.iv.mpf(m_inf))
    )
    lam_cert_iv = mp.iv.mpf(lam0_num) / mp.iv.mpf(lam0_den) - err_iv
    print(f"lower bound: lam0={lam0_num/lam0_den:.6f}, err<={float(err_iv.b):.3e}, cert>={float(lam_cert_iv.a):.9f}", file=sys.stderr)
    return lam_cert_iv


def certify_upper_bound():
    """Return an exact Fraction upper bound on e_0 via open 5 x 4 parallelogram."""
    Lx, Ly = 5, 4
    sites = [(x, y) for x in range(Lx) for y in range(Ly)]
    n = len(sites)
    sidx = {p: i for i, p in enumerate(sites)}
    bonds = []
    for i, (x, y) in enumerate(sites):
        for dx, dy in DIRS:
            q = (x + dx, y + dy)
            if q in sidx:
                bonds.append((i, sidx[q]))

    states = np.fromiter(
        (sum(1 << b for b in comb) for comb in combinations(range(n), n // 2)),
        dtype=np.uint32,
    )
    states.sort()
    dim = len(states)

    diag = np.zeros(dim, dtype=np.float64)
    flips = []
    for i, j in bonds:
        bi = np.uint32(1 << i)
        bj = np.uint32(1 << j)
        same = ((states & bi) != 0) == ((states & bj) != 0)
        diag += np.where(same, 0.25, -0.25)
        diff_idx = np.flatnonzero(~same)
        target_idx = np.searchsorted(states, states[diff_idx] ^ (bi | bj))
        flips.append((diff_idx, target_idx))

    def matvec(v):
        out = diag * v
        for d_idx, t_idx in flips:
            out[d_idx] += 0.5 * v[t_idx]
        return out

    # Lanczos (untrusted heuristic to find a low-energy variational state)
    rng = np.random.default_rng(42)
    q_prev = np.zeros(dim, dtype=np.float64)
    q = rng.standard_normal(dim)
    q /= np.linalg.norm(q)
    qs = [q]
    alphas = []
    betas = []
    beta = 0.0
    for it in range(45):
        w = matvec(q)
        if it > 0:
            w -= beta * q_prev
        alpha = float(np.dot(q, w))
        w -= alpha * q
        alphas.append(alpha)
        beta = float(np.linalg.norm(w))
        if beta < 1e-12:
            break
        betas.append(beta)
        q_prev = q
        q = w / beta
        qs.append(q)

    k = len(alphas)
    T = np.diag(alphas)
    for i in range(k - 1):
        T[i, i + 1] = betas[i]
        T[i + 1, i] = betas[i]
    _, evecs = np.linalg.eigh(T)
    c = evecs[:, 0]
    psi = np.zeros(dim, dtype=np.float64)
    for i in range(k):
        psi += c[i] * qs[i]

    # Round to integers with |psi_i| <= 10^5 -> max single-bond int64 sum <= 184756 * 10^10 < 2e15 << 9.2e18
    psi_int = np.rint(psi / np.max(np.abs(psi)) * 10**5).astype(np.int64)
    assert int(np.max(np.abs(psi_int))) <= 10**5

    # Exact integer evaluation of 4 * <psi | H_open | psi> and <psi | psi>
    num4 = 0
    for i, j in bonds:
        bi = np.uint32(1 << i)
        bj = np.uint32(1 << j)
        same = ((states & bi) != 0) == ((states & bj) != 0)
        num4 += int(np.sum(psi_int[same] ** 2, dtype=np.int64))
        num4 -= int(np.sum(psi_int[~same] ** 2, dtype=np.int64))
    for d_idx, t_idx in flips:
        num4 += 2 * int(np.sum(psi_int[d_idx] * psi_int[t_idx], dtype=np.int64))

    den = int(np.sum(psi_int * psi_int, dtype=np.int64))
    assert den > 0
    e_up = Fraction(num4, 4 * n * den)
    print(f"upper bound (5x4 open): e_0 <= {e_up.numerator}/{e_up.denominator} (~ {float(e_up):.9f})", file=sys.stderr)
    return e_up


def format_signed_decimal(int_val, decimals):
    sign = "-" if int_val < 0 else ""
    s = str(abs(int_val)).rjust(decimals + 1, "0")
    return f"{sign}{s[:-decimals]}.{s[-decimals:]}"


def main():
    mp.iv.dps = 50
    mp.mp.dps = 50

    lo_iv = certify_lower_bound()
    up_frac = certify_upper_bound()

    decimals = 6
    ten_pow = 10**decimals

    # Outward-rounded 6-decimal endpoints
    lo_int = int(mp.floor((lo_iv * ten_pow).a))
    assert (mp.iv.mpf(lo_int) / ten_pow).b <= lo_iv.a

    # Exact rational ceiling for upper bound: ceil(up_frac * ten_pow)
    scaled_up = up_frac * ten_pow
    hi_int = -(-scaled_up.numerator // scaled_up.denominator)
    assert up_frac <= Fraction(hi_int, ten_pow)

    lo_str = format_signed_decimal(lo_int, decimals)
    hi_str = format_signed_decimal(hi_int, decimals)

    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
