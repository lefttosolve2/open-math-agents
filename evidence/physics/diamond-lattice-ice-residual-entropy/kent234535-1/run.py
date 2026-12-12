#!/usr/bin/env python3
"""
Certified rigorous upper bound for the residual entropy configuration constant w
of the ice model on the diamond lattice (cubic ice Ic).

Mathematical proof outline (100% elementary, self-contained):
1. Primitive FCC representation of the diamond lattice:
   Unit cells (n1, n2, n3) in Z_{L1} x Z_{L2} x Z_{L3} each contain 2 vertices
   A(n1,n2,n3) and B(n1,n2,n3), with 4 edges per unit cell:
     - internal: A(n1,n2,n3) -- B(n1,n2,n3)
     - dir 1:    A(n1,n2,n3) -- B(n1-1,n2,n3)
     - dir 2:    A(n1,n2,n3) -- B(n1,n2-1,n3)
     - dir 3:    A(n1,n2,n3) -- B(n1,n2,n3-1)
   This is isomorphic to the periodic diamond lattice with N = 2*L1*L2*L3 vertices.

2. Schur trace inequality (for any real matrix A and integer m >= 1):
   By Schur triangularization, sum_i |lambda_i(A)|^2 <= ||A||_F^2 = Tr(A^T A).
   Hence:
     |Tr(A^{2m})| <= sum_i |lambda_i|^{2m} <= (sum_i |lambda_i|^2)^m <= (Tr(A^T A))^m.

3. Eliminating directions 1 and 2 (k1 = 2, k2 = 2):
   - In direction 1, let A1 be the transfer matrix across a slab of thickness k1 = 2.
     Then E(G_diam(4*m1, L2, L3)) = Tr(A1^{2*m1}) <= (Tr(A1^T A1))^{m1}.
     By global arrow-reversal symmetry of Eulerian orientations on the second copy,
     Tr(A1^T A1) equals the exact Eulerian orientation count E(G_refl1(4, L2, L3))
     of the reflected-in-dir-1 graph with cell orientations t1 = [+1, +1, -1, -1].
   - In direction 2, G_refl1 is translation-invariant; letting B2 be its dir-2 transfer
     matrix across thickness k2 = 2, the same Schur inequality gives:
       E(G_refl1(4, 4*m2, L3)) = Tr(B2^{2*m2}) <= (Tr(B2^T B2))^{m2} = E(G_refl12(4, 4, L3))^{m2},
     where G_refl12 has cell orientations t1 = [+1, +1, -1, -1], t2 = [+1, +1, -1, -1].

4. Eliminating direction 3 (L3 -> infinity):
   G_refl12(4, 4, L3) is periodic in direction 3 with period 1, 2*4*4 = 32 vertices per slice,
   and 4*4 = 16 cut edges between slices. Its dir-3 transfer matrix M is a non-negative
   integer matrix of dimension d = 2^16 = 65536, so
     E(G_refl12(4, 4, L3)) = Tr(M^{L3}) <= d * rho(M)^{L3}.
   Taking N-th roots (N = 32 * m1 * m2 * L3) and letting m1, m2, L3 -> infinity yields:
     w <= rho(M)^{1/32}.

5. Exact integer Collatz-Wielandt certification:
   For any strictly positive integer vector v > 0, since M >= 0,
     rho(M) <= max_s (M v)_s / v_s = P / Q.
   Because M preserves arrow flux (popcount of the 16-bit cut state), we normalize
   the power-iteration vector separately within each popcount sector so every sector
   stays O(scale) when rounded to positive int64 integers. We then evaluate M v in
   exact int64 arithmetic (with an a priori overflow proof) and certify a rational
   upper bound U such that P * U_den^32 <= Q * U_num^32 in exact Python big integers.

6. Lower bound:
   By the Pauling-Lieb-Schrijver theorem for 4-regular bipartite graphs (Lieb 1967;
   Schrijver 1983), E(G) >= (3/2)^N for every 4-regular bipartite graph on N vertices,
   hence w >= 3/2.
"""

import json
import sys
import time
from fractions import Fraction
import numpy as np


def cell_tensor_int(t1: int, t2: int) -> np.ndarray:
    """Exact int64 6-port tensor C[s_bot, s_top, eL, eR, eD, eU] for one (A, B) unit cell."""
    C = np.zeros((2, 2, 2, 2, 2, 2), dtype=np.int64)
    for sb in (0, 1):
        for st in (0, 1):
            for eL in (0, 1):
                for eR in (0, 1):
                    for eD in (0, 1):
                        for eU in (0, 1):
                            cnt = 0
                            for bi in (0, 1):
                                inA = sb + (1 - bi) + (eL if t1 == 1 else 1 - eR) + (eD if t2 == 1 else 1 - eU)
                                inB = (1 - st) + bi + (1 - eR if t1 == 1 else eL) + (1 - eU if t2 == 1 else eD)
                                if inA == 2 and inB == 2:
                                    cnt += 1
                            C[sb, st, eL, eR, eD, eU] = cnt
    return C


def build_row_tensor_int(t1: int, t2_list: list[int]) -> np.ndarray:
    """Build exact int64 row tensor R[eL, eR, s_bot, s_top] of shape (2^L2,)*4."""
    L2 = len(t2_list)
    dim = 1 << L2
    Cs = [cell_tensor_int(t1, t2) for t2 in t2_list]
    R = np.zeros((dim, dim, dim, dim), dtype=np.int64)
    for e_seam in (0, 1):
        cur = np.zeros((2, 1, 1, 1, 1), dtype=np.int64)
        cur[e_seam, 0, 0, 0, 0] = 1
        for j in range(L2):
            nxt = np.tensordot(cur, Cs[j], axes=([0], [4]))
            nxt = np.transpose(nxt, (8, 0, 6, 1, 7, 2, 4, 3, 5))
            d_new = 1 << (j + 1)
            cur = nxt.reshape((2, d_new, d_new, d_new, d_new))
        R += cur[e_seam]
    return R


def matvec_M(v: np.ndarray, R_list: list[np.ndarray]) -> np.ndarray:
    """Apply transfer matrix M to v of shape (dim,)*L1."""
    L1 = len(R_list)
    dim = R_list[0].shape[0]
    w = np.zeros_like(v)
    for e_seam in range(dim):
        cur = np.tensordot(R_list[0][e_seam], v, axes=([1], [0]))
        for i in range(1, L1 - 1):
            cur = np.tensordot(R_list[i], cur, axes=([0, 2], [0, i + 1]))
            perm = [0] + list(range(2, i + 2)) + [1] + list(range(i + 2, L1 + 1))
            cur = np.transpose(cur, perm)
        res = np.tensordot(cur, R_list[L1 - 1][:, e_seam, :, :], axes=([0, L1], [0, 1]))
        w += res
    return w


def main() -> None:
    t0 = time.time()
    k1, k2 = 2, 2
    L1, L2 = 2 * k1, 2 * k2  # 4 x 4
    N_verts = 2 * L1 * L2    # 32 vertices per slice
    t1_list = [1] * k1 + [-1] * k1
    t2_list = [1] * k2 + [-1] * k2
    dim = 1 << L2            # 16
    ncut = L1 * L2           # 16
    total_states = 1 << ncut # 65536

    print(f"Building exact int64 row tensors for k1={k1}, k2={k2} (L1={L1}, L2={L2}, N={N_verts})...", file=sys.stderr)
    R_plus_int = build_row_tensor_int(1, t2_list)
    R_minus_int = build_row_tensor_int(-1, t2_list)
    R_list_int = [R_plus_int if t == 1 else R_minus_int for t in t1_list]
    R_list_flt = [R.astype(np.float64) for R in R_list_int]

    # A priori overflow safety check for exact int64 matvec
    max_row_amp = max(int(np.max(np.sum(R, axis=(0, 2)))) for R in (R_plus_int, R_minus_int))
    scale = 10**9
    apriori_max_entry = dim * (max_row_amp ** L1) * scale
    assert apriori_max_entry < (1 << 62), f"Potential int64 overflow: {apriori_max_entry}"
    print(f"A priori int64 max entry bound: {apriori_max_entry} < 2^62 (exact, zero overflow)", file=sys.stderr)

    # Precompute popcount sector masks so each flux sector converges cleanly to O(1)
    popcounts = np.array([bin(s).count("1") for s in range(total_states)], dtype=np.int32)
    sector_masks = [popcounts == k for k in range(ncut + 1)]

    # Power iteration in float64 with per-sector normalization
    v = np.ones((dim,) * L1, dtype=np.float64)
    n_iter = 25
    for it in range(1, n_iter + 1):
        w = matvec_M(v, R_list_flt)
        if it % 5 == 0 or it == n_iter:
            cw_ub = float(np.max(w / v)) ** (1.0 / N_verts)
            print(f"  iter {it:2d}: flt_CW_ub={cw_ub:.10f} ({time.time()-t0:.1f}s)", file=sys.stderr)
        w_flat = w.reshape(-1)
        v_flat_new = np.empty_like(w_flat)
        for mask in sector_masks:
            mval = float(np.max(w_flat[mask]))
            v_flat_new[mask] = w_flat[mask] / mval if mval > 0.0 else 1.0
        v = v_flat_new.reshape((dim,) * L1)

    # Convert to strictly positive exact int64 vector (every sector has max == scale)
    v_scaled = np.rint(v * scale).astype(np.int64)
    v_int = np.maximum(np.int64(1), v_scaled)
    assert np.all(v_int > 0) and int(np.max(v_int)) <= scale

    # Exact int64 matrix-vector product w_int = M @ v_int
    print("Running exact int64 Collatz-Wielandt certification pass...", file=sys.stderr)
    w_int = matvec_M(v_int, R_list_int)
    assert np.all(w_int >= 0) and int(np.max(w_int)) <= apriori_max_entry

    # Exact rational maximum ratio P / Q = max_s (w_int[s] / v_int[s])
    v_flat = v_int.reshape(-1)
    w_flat = w_int.reshape(-1)
    best_p = int(w_flat[0])
    best_q = int(v_flat[0])
    for i in range(1, total_states):
        wi = int(w_flat[i])
        vi = int(v_flat[i])
        if wi * best_q > best_p * vi:
            best_p, best_q = wi, vi

    max_ratio = Fraction(best_p, best_q)
    print(f"Exact Collatz-Wielandt bound: rho(M) <= {max_ratio.numerator}/{max_ratio.denominator} "
          f"({float(max_ratio):.6f})", file=sys.stderr)

    # Certify tight 8-decimal-place rational upper bound hi = hi_num / 10^8 such that
    # max_ratio <= (hi_num / 10^8)^32, verified in exact Python big-integer arithmetic!
    D = 10**8
    D_pow = D ** N_verts
    hi_est = int(float(max_ratio) ** (1.0 / N_verts) * D)
    while max_ratio.numerator * D_pow > max_ratio.denominator * (hi_est ** N_verts):
        hi_est += 1
    while hi_est > 1 and max_ratio.numerator * D_pow <= max_ratio.denominator * ((hi_est - 1) ** N_verts):
        hi_est -= 1
    assert max_ratio.numerator * D_pow <= max_ratio.denominator * (hi_est ** N_verts)

    hi_str = f"{hi_est // D}.{hi_est % D:08d}"
    lo_str = "3/2"
    print(f"Certified exact interval: [{lo_str}, {hi_str}] in {time.time()-t0:.2f}s", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
