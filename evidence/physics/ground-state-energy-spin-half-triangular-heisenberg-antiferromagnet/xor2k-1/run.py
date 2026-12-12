"""Certified enclosure for ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet.

Certifies:
    e_0 in [-119/200, -7/16] = [-0.595, -0.4375]
in 100% exact integer / rational arithmetic (zero floating-point trust).

Lower bound (-119/200 = -0.595, beating the -0.60 progress bar and the -0.64135 record):
  Decomposes the periodic L x L triangular-lattice Heisenberg Hamiltonian H_L (for any L >= 10)
  as an exact D_6 x Lambda_L average of a 13-site D_6-symmetric cluster Hamiltonian H_C containing:
    - nearest-neighbor (d^2 = 1) spin-exchange bonds with exact total weight 3,
    - zero-sum 2-body bonds (d^2 = 3, 4) with exact total weight 0 per distance class,
    - zero-sum disjoint 4-body terms (S_i.S_j)(S_k.S_l) with exact total weight 0 per
      (Lambda x D_6)-congruence class.
  Consequently H_L = (1/12) sum_{r in Lambda_L} sum_{g in D_6} H_{g(C)+r} identically.
  Positivity of H_C - (-119/200)*I on all 2^13 = 8192 states is certified sector-by-sector for
  n_up = 0..6 (n_up = 7..13 follow identically by global spin-flip symmetry prod sigma^x):
    - Each sector is block-diagonalized via an exact invertible integer Z_2 x Z_2 basis B_chi
      (180-degree rotation + reflection), so M >= 0 iff B_chi^T M B_chi >= 0 for all 4 characters.
    - For each exact integer block A_int = B_chi^T (Q (H_C - a I)) B_chi, an approximate
      Cholesky factor is rounded to an exact integer matrix L_int (scale S = 4096), and we
      verify in exact non-overflowing int64 arithmetic (explicitly asserting every product
      bound < 2^62) that R = S^2 * A_int - L_int @ L_int.T is strictly diagonally dominant.
      By Gershgorin's circle theorem, R > 0, hence S^2 * A_int = L_int L_int^T + R > 0.

Upper bound (-7/16 = -0.4375):
  Exact rational expectation value of the SU(2)-singlet ground state on a 4-site 2x2 rhombus
  (5 nearest-neighbor bonds; exact ground energy -7/4 per 4 sites = -7/16 per site). Because
  this state is an SU(2) singlet, <S_i> = 0 on every site, so the product state tiling the
  triangular lattice has zero inter-cluster bond energy and exact energy -7/16 per site.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
import numpy as np


# Exact integer numerator vector (denominator DEN = 10000) for the 44 zero-sum basis operators.
DEN = 10000
THETA_INT = [
    9192, 5810, 3807, 1192, -2549, 120, -3559, -1172, 1920, 635,
    -2071, -143, -768, 261, -3484, 99, 3446, -585, 342, 508,
    406, -1403, 664, 203, 276, -116, 1861, -866, 97, 383,
    -2279, -3011, 1223, -2441, -2416, 262, -1313, -3671, 1893, 113,
    -3886, 857, -71, 468,
]
A_CLAIM = Fraction(-119, 200)   # -0.595
B_CLAIM = Fraction(-7, 16)      # -0.4375


def dist2(p: tuple[int, int], q: tuple[int, int]) -> int:
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return dx * dx + dx * dy + dy * dy


def rot60(p: tuple[int, int]) -> tuple[int, int]:
    return (-p[1], p[0] + p[1])


def refl(p: tuple[int, int]) -> tuple[int, int]:
    return (p[1], p[0])


def make_d6():
    ops = []
    for r in range(6):
        for f in (False, True):
            def make_op(rr: int, ff: bool):
                def op(p: tuple[int, int]) -> tuple[int, int]:
                    q = p
                    for _ in range(rr):
                        q = rot60(q)
                    if ff:
                        q = refl(q)
                    return q
                return op
            ops.append(make_op(r, f))
    return ops


D6 = make_d6()


def canon_quad_type(
    pa: tuple[int, int], pb: tuple[int, int],
    pc: tuple[int, int], pd: tuple[int, int],
):
    best = None
    for p1, p2, p3, p4 in (
        (pa, pb, pc, pd), (pb, pa, pc, pd), (pa, pb, pd, pc), (pb, pa, pd, pc),
        (pc, pd, pa, pb), (pd, pc, pa, pb), (pc, pd, pb, pa), (pd, pc, pb, pa),
    ):
        q2 = (p2[0] - p1[0], p2[1] - p1[1])
        q3 = (p3[0] - p1[0], p3[1] - p1[1])
        q4 = (p4[0] - p1[0], p4[1] - p1[1])
        for op in D6:
            cand = (op(q2), op(q3), op(q4))
            if best is None or cand < best:
                best = cand
    return best


def verify_upper_bound_4site() -> Fraction:
    """Exact verification of the 4-site 2x2 rhombus SU(2)-singlet product state (e_0 <= -7/16)."""
    # Rhombus sites 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1) in 60-deg coords -> 5 NN edges:
    # (0,1), (0,2), (1,2) [short diagonal d2=1], (1,3), (2,3).
    edges = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    # Exact unnormalized singlet state |psi> = 2(|0110> + |1001>) - (|0011> + |1100> + |0101> + |1010>)
    # Wait: sites (1,2) are the diagonal pair (triplet), (0,3) are the opposite corners (triplet),
    # coupled to total spin S = 0:
    #   |T+>_12 |T->_03 + |T->_12 |T+>_03 - |T0>_12 |T0>_03
    # In bit order b3 b2 b1 b0 (site i at bit i):
    #   |T+>_12 |T->_03: bits 1,2=1, bits 0,3=0 -> 0b0110 = 6 (coeff +2)
    #   |T->_12 |T+>_03: bits 1,2=0, bits 0,3=1 -> 0b1001 = 9 (coeff +2)
    #   -|T0>_12 |T0>_03: -( |01>+|10> )_12 ( |01>+|10> )_03 / 2 ->
    #     bits(1,2) in {01,10}, bits(0,3) in {01,10}: 0b0011=3, 0b0101=5, 0b1010=10, 0b1100=12 (coeff -1 each)
    psi = [Fraction(0)] * 16
    psi[0b0110] = Fraction(2)
    psi[0b1001] = Fraction(2)
    for st in (0b0011, 0b0101, 0b1010, 0b1100):
        psi[st] = Fraction(-1)

    norm2 = sum(c * c for c in psi)
    assert norm2 == Fraction(12)

    # Check exact SU(2) singlet: S_tot^2 |psi> = 0, i.e., sum_{i<j} S_i.S_j |psi> = -(3/4)*4/2 |psi> = -3/2 |psi>
    def apply_bond(vec, u, v):
        out = [Fraction(0)] * 16
        bu, bv = 1 << u, 1 << v
        mk = bu | bv
        for s, c in enumerate(vec):
            if c == 0:
                continue
            if bool(s & bu) == bool(s & bv):
                out[s] += c * Fraction(1, 4)
            else:
                out[s] -= c * Fraction(1, 4)
                out[s ^ mk] += c * Fraction(1, 2)
        return out

    # Verify S_tot^2 |psi> = 0 identically (so <psi| S_i |psi> = 0 for all i by Wigner-Eckart)
    stot_pair = [Fraction(0)] * 16
    for i in range(4):
        for j in range(i + 1, 4):
            av = apply_bond(psi, i, j)
            for s in range(16):
                stot_pair[s] += av[s]
    # S_tot^2 = 3/4 * 4 + 2 * sum_{i<j} S_i.S_j = 3 + 2 * stot_pair
    for s in range(16):
        assert Fraction(3) * psi[s] + Fraction(2) * stot_pair[s] == Fraction(0)

    # Compute exact <psi| H_rhombus |psi> / <psi|psi>
    h_psi = [Fraction(0)] * 16
    for u, v in edges:
        av = apply_bond(psi, u, v)
        for s in range(16):
            h_psi[s] += av[s]
    energy = sum(psi[s] * h_psi[s] for s in range(16)) / norm2
    assert energy == Fraction(-7, 4), f"Expected -7/4, got {energy}"
    per_site = energy / Fraction(4)
    assert per_site == B_CLAIM
    return per_site


def verify_lower_bound_c13() -> Fraction:
    """Exact int64 Gershgorin-Cholesky certification of e_0 >= -119/200 on all 2^13 states."""
    c13 = sorted([(x, y) for x in range(-3, 4) for y in range(-3, 4) if x * x + x * y + y * y <= 3])
    n = len(c13)
    assert n == 13
    pos = {p: i for i, p in enumerate(c13)}

    # 1. Enumerate all 2-body orbits and disjoint short-edge 4-body orbits under D6
    pair_orbits: dict[tuple[int, int, int], list[tuple[int, int]]] = {}
    for i in range(n):
        for j in range(i + 1, n):
            d2 = dist2(c13[i], c13[j])
            ri = dist2(c13[i], (0, 0))
            rj = dist2(c13[j], (0, 0))
            pair_orbits.setdefault((d2, min(ri, rj), max(ri, rj)), []).append((i, j))

    short_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if dist2(c13[i], c13[j]) in (1, 3, 4)]
    quad_by_type_and_orbit: dict = {}
    for idx1 in range(len(short_edges)):
        i, j = short_edges[idx1]
        for idx2 in range(idx1 + 1, len(short_edges)):
            k, l = short_edges[idx2]
            if len({i, j, k, l}) < 4:
                continue
            ct = canon_quad_type(c13[i], c13[j], c13[k], c13[l])
            best_o = None
            for op in D6:
                e1 = tuple(sorted((pos[op(c13[i])], pos[op(c13[j])])))
                e2 = tuple(sorted((pos[op(c13[k])], pos[op(c13[l])])))
                cand = tuple(sorted((e1, e2)))
                if best_o is None or cand < best_o:
                    best_o = cand
            quad_by_type_and_orbit.setdefault(ct, {}).setdefault(best_o, []).append(((i, j), (k, l)))

    multi_quad_types = {ct: orbs for ct, orbs in quad_by_type_and_orbit.items() if len(orbs) >= 2}

    # 2. Construct exact Fraction weights and verify exact zero-sum & d2=1 sum=3 identities!
    by_d2: dict[int, list[tuple[tuple[int, int, int], int]]] = {}
    for k, pairs in sorted(pair_orbits.items()):
        by_d2.setdefault(k[0], []).append((k, len(pairs)))

    w2_exact: dict[tuple[int, int], Fraction] = {}
    k0_1, c0_1 = by_d2[1][0]
    for p in pair_orbits[k0_1]:
        w2_exact[p] = Fraction(3, c0_1)

    bi = 0
    for d2, items in sorted(by_d2.items()):
        if len(items) < 2:
            continue
        k0, c0 = items[0]
        for k, ck in items[1:]:
            tv = Fraction(THETA_INT[bi], DEN)
            bi += 1
            for p in pair_orbits[k]:
                w2_exact[p] = w2_exact.get(p, Fraction(0)) + tv / ck
            for p in pair_orbits[k0]:
                w2_exact[p] = w2_exact.get(p, Fraction(0)) - tv / c0

    w4_exact: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
    for ct, orbs in sorted(multi_quad_types.items()):
        orb_list = sorted(orbs.items())
        ok0, q0 = orb_list[0]
        c0 = len(q0)
        for ok, qk in orb_list[1:]:
            tv = Fraction(THETA_INT[bi], DEN)
            bi += 1
            ck = len(qk)
            for q in qk:
                w4_exact[q] = w4_exact.get(q, Fraction(0)) + tv / ck
            for q in q0:
                w4_exact[q] = w4_exact.get(q, Fraction(0)) - tv / c0
    assert bi == len(THETA_INT)

    # Exact Fraction verification of lattice sum identity:
    # (1/12) sum_{r, g in D6} H_{g(C13)+r} == H_Lambda identically!
    sum_d2: dict[int, Fraction] = {}
    for (i, j), w in w2_exact.items():
        d2 = dist2(c13[i], c13[j])
        sum_d2[d2] = sum_d2.get(d2, Fraction(0)) + w
    assert sum_d2[1] == Fraction(3, 1), f"NN sum must be 3, got {sum_d2[1]}"
    for d2, s in sum_d2.items():
        if d2 != 1:
            assert s == Fraction(0, 1), f"d2={d2} sum must be 0, got {s}"

    sum_ct: dict = {}
    for (e1, e2), w in w4_exact.items():
        assert len({e1[0], e1[1], e2[0], e2[1]}) == 4
        ct = canon_quad_type(c13[e1[0]], c13[e1[1]], c13[e2[0]], c13[e2[1]])
        sum_ct[ct] = sum_ct.get(ct, Fraction(0)) + w
    for ct, s in sum_ct.items():
        assert s == Fraction(0, 1), f"4B congruence class sum must be 0, got {s}"

    # Verify D6 invariance of weights on C13 (ensures exact commutation with Z2 x Z2!)
    for op in D6:
        for (i, j), w in w2_exact.items():
            img = tuple(sorted((pos[op(c13[i])], pos[op(c13[j])])))
            assert w2_exact.get(img, Fraction(0)) == w
        for (e1, e2), w in w4_exact.items():
            ie1 = tuple(sorted((pos[op(c13[e1[0]])], pos[op(c13[e1[1]])])))
            ie2 = tuple(sorted((pos[op(c13[e2[0]])], pos[op(c13[e2[1]])])))
            img = tuple(sorted((ie1, ie2)))
            assert w4_exact.get(img, Fraction(0)) == w

    # 3. Exact integer scaling Q so every term of Q * (H_C - A_CLAIM * I) is an exact integer!
    lcm_d = A_CLAIM.denominator
    for w in w2_exact.values():
        lcm_d = math.lcm(lcm_d, w.denominator)
    for w in w4_exact.values():
        lcm_d = math.lcm(lcm_d, w.denominator)
    Q = 16 * lcm_d
    assert Q == 1920000

    # Pre-scale exact integer coefficients:
    # 2B: coeff2 * (4 S_i.S_j), 4B: coeff4 * (4 S_i.S_j)(4 S_k.S_l)
    w2_int = []
    for (u, v), w in w2_exact.items():
        if w != 0:
            num = w * Q
            assert num.denominator == 1 and int(num) % 4 == 0
            w2_int.append((u, v, int(num) // 4))

    w4_int = []
    for ((u1, v1), (u2, v2)), w in w4_exact.items():
        if w != 0:
            num = w * Q
            assert num.denominator == 1 and int(num) % 16 == 0
            w4_int.append((u1, v1, u2, v2, int(num) // 16))

    shift_frac = -A_CLAIM * Q
    assert shift_frac.denominator == 1
    shift_int = int(shift_frac)

    # Commuting involutions g1 (180-deg rot) and g2 (reflection) of C13
    perm_g1 = [pos[(-p[0], -p[1])] for p in c13]
    perm_g2 = [pos[(p[1], p[0])] for p in c13]

    def apply_perm(s: int, perm: list[int]) -> int:
        out = 0
        for i, pi in enumerate(perm):
            if (s >> i) & 1:
                out |= 1 << pi
        return out

    # 4. Certify EVERY Sz sector n_up = 0..6 (n_up = 7..13 identical by global spin-flip symmetry!)
    S_CHOL = 4096
    S_SQ = S_CHOL * S_CHOL

    for ku in range(0, 7):
        sts = np.array([s for s in range(1 << n) if s.bit_count() == ku], dtype=np.int32)
        dm = len(sts)
        si = {int(s): i for i, s in enumerate(sts)}

        # Build Z2 x Z2 orbits
        visited = set()
        orbits_z = []
        for s_np in sts:
            s = int(s_np)
            if s in visited:
                continue
            s1 = apply_perm(s, perm_g1)
            s2 = apply_perm(s, perm_g2)
            s3 = apply_perm(s1, perm_g2)
            orb = (s, s1, s2, s3)
            visited.update(orb)
            orbits_z.append(orb)

        # Build dense integer matrix M_int = Q * (H_C - A_CLAIM * I) on sector ku (dim <= 1716)
        # Note: applying directly via vectorized bitmasks is pure NumPy, exact int64, and <1s!
        M = np.zeros((dm, dm), dtype=np.int64)
        np.fill_diagonal(M, shift_int)
        idx_all = np.arange(dm, dtype=np.int32)

        # Lookup table from 13-bit state -> index in sts (-1 if not in sector)
        lut = np.full(1 << n, -1, dtype=np.int32)
        lut[sts] = idx_all

        # 2-body contributions: coeff * (4 S_u.S_v)
        # Diagonal: +coeff if same spin, -coeff if opposite; off-diag (u<->v flip): +2*coeff if opposite
        for u, v, coeff in w2_int:
            same = (((sts >> u) & 1) == ((sts >> v) & 1))
            M[idx_all, idx_all] += np.where(same, coeff, -coeff)
            opp_idx = idx_all[~same]
            if len(opp_idx):
                flipped = lut[sts[opp_idx] ^ ((1 << u) | (1 << v))]
                M[opp_idx, flipped] += 2 * coeff

        # 4-body contributions (disjoint edges e1=(u1,v1), e2=(u2,v2)):
        # (4 S_u1.S_v1)(4 S_u2.S_v2) acts as tensor product of 2-site operators!
        for u1, v1, u2, v2, coeff in w4_int:
            same1 = (((sts >> u1) & 1) == ((sts >> v1) & 1))
            same2 = (((sts >> u2) & 1) == ((sts >> v2) & 1))
            s1_sgn = np.where(same1, np.int64(1), np.int64(-1))
            s2_sgn = np.where(same2, np.int64(1), np.int64(-1))
            # (diag1 * diag2)
            M[idx_all, idx_all] += coeff * (s1_sgn * s2_sgn)
            m1 = (1 << u1) | (1 << v1)
            m2 = (1 << u2) | (1 << v2)
            # (off1 * diag2): opposite on e1
            o1 = idx_all[~same1]
            if len(o1):
                f1 = lut[sts[o1] ^ m1]
                M[o1, f1] += (2 * coeff) * s2_sgn[o1]
            # (diag1 * off2): opposite on e2
            o2 = idx_all[~same2]
            if len(o2):
                f2 = lut[sts[o2] ^ m2]
                M[o2, f2] += (2 * coeff) * s1_sgn[o2]
            # (off1 * off2): opposite on both e1 and e2
            o12 = idx_all[(~same1) & (~same2)]
            if len(o12):
                f12 = lut[sts[o12] ^ (m1 | m2)]
                M[o12, f12] += 4 * coeff

        assert np.array_equal(M, M.T), f"M not symmetric at ku={ku}"

        # Block-diagonalize via invertible integer Z2 x Z2 basis B (exact check: off-blocks == 0!)
        blocks_B = []
        for c1 in (1, -1):
            for c2 in (1, -1):
                cols = []
                for s0, s1, s2, s3 in orbits_z:
                    acc: dict[int, int] = {}
                    for st_g, sgn in ((s0, 1), (s1, c1), (s2, c2), (s3, c1 * c2)):
                        acc[st_g] = acc.get(st_g, 0) + sgn
                    nz = [(si[st_g], val) for st_g, val in acc.items() if val != 0]
                    if not nz:
                        continue
                    g = abs(nz[0][1])
                    cols.append([(r_i, val // g) for r_i, val in nz])
                bdim = len(cols)
                B = np.zeros((dm, bdim), dtype=np.int64)
                for col_i, entries in enumerate(cols):
                    for r_i, val in entries:
                        B[r_i, col_i] = val
                blocks_B.append(B)

        # Verify that the 4 integer blocks form a complete orthogonal decomposition of R^dm:
        # total column count == dm, and B_a^T B_b == 0 for a != b, and B_a^T B_a is strictly positive diagonal!
        assert sum(B.shape[1] for B in blocks_B) == dm
        for a_i in range(4):
            Ba = blocks_B[a_i]
            if Ba.shape[1] == 0:
                continue
            Gaa = Ba.T @ Ba
            assert np.array_equal(Gaa, np.diag(np.diag(Gaa))) and int(np.min(np.diag(Gaa))) > 0
            for b_i in range(a_i + 1, 4):
                Bb = blocks_B[b_i]
                if Bb.shape[1] == 0:
                    continue
                assert not np.any(Ba.T @ Bb), "Basis blocks not orthogonal!"
                assert not np.any(Ba.T @ M @ Bb), "M has non-zero cross-block coupling!"

        # Certify EVERY diagonal block A_int = B^T M B is strictly positive definite via
        # exact non-overflowing int64 Gershgorin-Cholesky: S^2 * A_int = L_int L_int^T + R, R > 0!
        for B in blocks_B:
            bdim = B.shape[1]
            if bdim == 0:
                continue
            A_int = B.T @ M @ B
            assert np.array_equal(A_int, A_int.T)

            # Untrusted float hint to construct integer Cholesky factor L_int
            A_f = A_int.astype(np.float64)
            min_ev = float(np.linalg.eigvalsh(A_f)[0])
            assert min_ev > 0.0, f"ku={ku} bdim={bdim} min_ev={min_ev} <= 0"
            L_f = np.linalg.cholesky(A_f - (0.5 * min_ev) * np.eye(bdim))
            L_int = np.rint(L_f * S_CHOL).astype(np.int64)

            # Explicit int64 non-overflow guards (every intermediate sum strictly < 2^62)
            max_A = int(np.max(np.abs(A_int)))
            max_L = int(np.max(np.abs(L_int)))
            assert max_A * S_SQ < (1 << 62), f"A*S^2 overflow risk: {max_A * S_SQ}"
            assert bdim * max_L * max_L < (1 << 62), f"L@L.T overflow risk: {bdim * max_L * max_L}"

            # Exact integer residual R = S^2 * A_int - L_int @ L_int^T
            R = A_int * S_SQ - (L_int @ L_int.T)
            diag_R = np.diag(R)
            # Safe row-sum of |R_ij| (Python arbitrary-precision int sum to prevent any int64 sum overflow!)
            for row_i in range(bdim):
                d_val = int(diag_R[row_i])
                off_val = sum(abs(int(x)) for x in R[row_i]) - abs(d_val)
                assert d_val > off_val, (
                    f"Gershgorin check failed at ku={ku}, row={row_i}: diag={d_val} <= off={off_val}"
                )

    return A_CLAIM


def main() -> None:
    lo = verify_lower_bound_c13()
    hi = verify_upper_bound_4site()
    assert lo < hi
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))


if __name__ == "__main__":
    main()
