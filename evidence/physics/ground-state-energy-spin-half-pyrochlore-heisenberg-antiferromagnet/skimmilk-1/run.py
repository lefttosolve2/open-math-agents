#!/usr/bin/env python3
"""Exact rational tetrahedron-PSD lower bound and 12-site coupled hard-hexagon singlet upper bound
for the spin-1/2 pyrochlore Heisenberg antiferromagnet.

Certifies e_0 in [-3/4, -471216/1000000] in 100% pure exact integer / Fraction arithmetic
(beating the open-problem progress threshold b < -0.46713 by > 0.00408):

1. Lower bound e_0 >= -3/4: every nearest-neighbor bond of the pyrochlore lattice belongs to a
   unique 4-site regular tetrahedron (1/2 tetrahedron per site); exact rational pivoted LDL^T
   certifies H_tet + (3/2) I_16 >= 0, proving e_0 >= (1/2) * (-3/2) = -3/4.
2. Upper bound e_0 <= -471216/1000000 = -0.471216 < -0.46713:
   - On the 2 x 2 x 3 conventional cubic supercell of the FCC pyrochlore lattice (det M = 48
     primitive FCC cells, 192 sites), 16 explicit 12-site clusters C_0, ..., C_15 are verified by
     exact modular integer arithmetic to cover all 192 equivalence classes of P / (M Z^3) once,
     yielding an exact vertex-disjoint tiling of the entire infinite pyrochlore lattice.
   - Each 12-site cluster C_r is verified by exact Euclidean distance^2 = 2 checks in R^3 to have
     the identical 16-bond induced subgraph G_12: two 6-site kagome hexagons joined by a complete
     4-site bridging tetrahedron.
   - An explicit exact integer linear combination |psi_12> of the 132 non-crossing Rumer singlet
     valence-bond matchings is expanded in the 924-dimensional S^z = 0 basis, explicitly verified
     to satisfy S^+ |psi_12> = 0 (hence S_tot^2 |psi_12> = 0 and <S_i> = 0 on every site, so all
     inter-cluster bonds vanish identically), and evaluated in exact integer arithmetic to satisfy
     <psi_12 | H_12 | psi_12> / (12 <psi_12 | psi_12>) <= -471216/1000000.
"""

from fractions import Fraction
from itertools import combinations
import json

# Scaled FCC primitive lattice vectors (x4 so nearest-neighbor distance^2 == 2) and 4-site basis:
A1 = (0, 2, 2)
A2 = (2, 0, 2)
A3 = (2, 2, 0)
BASIS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))

# 2 x 2 x 3 conventional cubic supercell matrix M (columns are supercell vectors in FCC basis):
# col0 = (-2, 2, 2), col1 = (2, -2, 2), col2 = (3, 3, -3); det(M) = 48 -> 192 pyrochlore sites.
M_MAT = ((-2, 2, 3), (2, -2, 3), (2, 2, -3))
# Exact adjugate adj(M) = det(M) * M^{-1} (verified directly against M * adj(M) == 48 * I_3):
ADJ_M = ((0, 12, 12), (12, 0, 12), (8, 8, 0))
DET_M = 48

# Canonical 12-site, 16-bond tetrahedron-bridged double-hexagon graph:
# Hexagon A: 0-1-2-3-5-4-0; Hexagon B: 6-7-9-8-10-11-6; bridging tetrahedron: {1, 2, 8, 10}.
CANON_EDGES = (
    (0, 1), (0, 4), (1, 2), (1, 8), (1, 10), (2, 3), (2, 8), (2, 10),
    (3, 5), (4, 5), (6, 7), (6, 11), (7, 9), (8, 9), (8, 10), (10, 11),
)

# 16 vertex-disjoint 12-site clusters (each site as (n1, n2, n3, mu) in Z^3 x {0, 1, 2, 3})
# tiling all 192 sites of P / (M Z^3):
CLUSTERS_12 = (
    ((0, 3, 0, 2), (0, 3, 0, 3), (0, 3, 1, 0), (0, 3, 1, 2), (0, 4, 0, 0), (0, 4, 0, 3),
     (-1, 2, 2, 1), (-1, 2, 2, 2), (-1, 3, 1, 1), (-1, 3, 1, 3), (0, 2, 1, 2), (0, 2, 1, 3)),
    ((1, -1, 0, 3), (1, -1, 0, 2), (1, 0, 0, 0), (1, 0, 0, 3), (1, -1, 1, 0), (1, -1, 1, 2),
     (0, 0, -1, 1), (0, 0, -1, 3), (0, 0, 0, 1), (0, 0, 0, 0), (1, 0, -1, 3), (1, 0, -1, 0)),
    ((0, 0, 1, 0), (0, 0, 1, 2), (0, 1, 0, 3), (0, 1, 0, 0), (0, 0, 0, 3), (0, 0, 0, 2),
     (-1, 1, 2, 0), (-1, 1, 2, 1), (0, 1, 1, 0), (0, 1, 1, 3), (-1, 1, 1, 1), (-1, 1, 1, 3)),
    ((1, -1, 1, 3), (1, -1, 2, 0), (1, -1, 2, 1), (2, -1, 1, 3), (1, -1, 1, 1), (2, -1, 1, 0),
     (1, -1, 3, 2), (1, 0, 2, 3), (1, -1, 2, 2), (1, 0, 2, 0), (1, -1, 2, 3), (1, -1, 3, 0)),
    ((0, 0, 1, 3), (0, 0, 2, 0), (0, 0, 2, 1), (1, 0, 1, 3), (0, 0, 1, 1), (1, 0, 1, 0),
     (0, 0, 3, 2), (0, 1, 2, 3), (0, 0, 2, 2), (0, 1, 2, 0), (0, 0, 2, 3), (0, 0, 3, 0)),
    ((2, -1, 0, 2), (2, 0, 0, 0), (2, 0, 0, 1), (3, -1, 0, 2), (2, -1, 0, 1), (3, -1, 0, 0),
     (1, 0, 1, 2), (1, 1, 0, 3), (2, 0, 0, 2), (1, 1, 0, 1), (2, 0, 0, 3), (1, 0, 1, 1)),
    ((0, 1, -1, 2), (0, 2, -1, 0), (0, 2, -1, 1), (1, 1, -1, 2), (0, 1, -1, 1), (1, 1, -1, 0),
     (-1, 2, 0, 2), (-1, 3, -1, 3), (0, 2, -1, 2), (-1, 3, -1, 1), (0, 2, -1, 3), (-1, 2, 0, 1)),
    ((0, 1, 0, 2), (0, 2, 0, 0), (0, 2, 0, 1), (1, 1, 0, 2), (0, 1, 0, 1), (1, 1, 0, 0),
     (-1, 2, 1, 2), (-1, 3, 0, 3), (0, 2, 0, 2), (-1, 3, 0, 1), (0, 2, 0, 3), (-1, 2, 1, 1)),
    ((0, 2, 1, 0), (0, 2, 1, 1), (1, 1, 1, 2), (1, 1, 1, 0), (0, 1, 1, 2), (0, 1, 1, 1),
     (1, 3, 0, 0), (1, 3, 0, 3), (1, 2, 1, 0), (1, 2, 1, 2), (1, 2, 0, 3), (1, 2, 0, 2)),
    ((-3, 0, 1, 0), (-3, 0, 1, 1), (-2, 0, 0, 3), (-2, 0, 0, 0), (-3, 0, 0, 3), (-3, 0, 0, 1),
     (-2, -1, 2, 0), (-2, -1, 2, 2), (-2, 0, 1, 0), (-2, 0, 1, 3), (-2, -1, 1, 2), (-2, -1, 1, 3)),
    ((-2, -1, 0, 3), (-2, -1, 0, 1), (-1, -1, 0, 0), (-1, -1, 0, 3), (-2, -1, 1, 0), (-2, -1, 1, 1),
     (-1, -2, -1, 2), (-1, -2, -1, 3), (-1, -2, 0, 2), (-1, -2, 0, 0), (-1, -1, -1, 3), (-1, -1, -1, 0)),
    ((0, -3, 0, 1), (1, -3, 0, 0), (1, -3, 0, 3), (0, -3, 1, 1), (0, -3, 0, 3), (0, -3, 1, 0),
     (1, -2, 0, 1), (2, -3, 0, 2), (1, -3, 0, 1), (2, -3, 0, 0), (1, -3, 0, 2), (1, -2, 0, 0)),
    ((-1, -2, 0, 1), (0, -2, 0, 0), (0, -2, 0, 3), (-1, -2, 1, 1), (-1, -2, 0, 3), (-1, -2, 1, 0),
     (0, -1, -1, 1), (1, -2, -1, 2), (0, -2, 0, 1), (1, -2, -1, 3), (0, -2, 0, 2), (0, -1, -1, 3)),
    ((-1, -1, 1, 1), (0, -1, 1, 0), (0, -1, 1, 2), (-1, 0, 1, 1), (-1, -1, 1, 2), (-1, 0, 1, 0),
     (0, -2, 2, 1), (1, -2, 1, 3), (0, -1, 1, 1), (1, -2, 1, 2), (0, -1, 1, 3), (0, -2, 2, 2)),
    ((-1, -1, 0, 2), (-1, 0, 0, 0), (-1, 0, 0, 1), (0, -1, 0, 2), (-1, -1, 0, 1), (0, -1, 0, 0),
     (-2, 0, 1, 2), (-2, 1, 0, 3), (-1, 0, 0, 2), (-2, 1, 0, 1), (-1, 0, 0, 3), (-2, 0, 1, 1)),
    ((-2, 0, -1, 2), (-2, 0, -1, 1), (-1, 0, -2, 3), (-1, 0, -2, 2), (-2, 1, -2, 3), (-2, 1, -2, 1),
     (0, -1, -1, 0), (0, -1, -1, 2), (-1, 0, -1, 0), (-1, 0, -1, 1), (-1, -1, -1, 2), (-1, -1, -1, 1)),
)

# Exact integer weights in the 132-dimensional non-crossing Rumer singlet basis of G_12:
RUMER_WEIGHTS = (
    10000, 1088, 1819, -4105, -5924, -60, -60, -316, 815, -266, 50, 80, 785, 0, 2656, 240,
    321, -1025, -1346, -133, -133, -491, -491, -316, 602, -918, 614, 81, -266, 50, 80, 785,
    0, -790, 128, -538, 73, 1484, 0, -8, 0, 213, -5133, -1623, -1398, 2945, 4343, -25,
    -25, -133, 358, -115, 18, 39, 337, 0, -3351, -1061, -1025, 1999, 3024, 2656, 240, 321,
    -1025, -1346, -115, -115, -154, -154, -133, -133, 165, 165, 0, 0, -266, 524, -346, -94,
    73, -316, 602, 389, 0, -714, 81, 0, 0, -213, -231, 35, 78, 675, 0, -308,
    37, -596, 66, 154, 0, -7, 0, 193, -266, 50, 80, 785, 0, 331, -59, 0,
    0, -74, 73, 0, 0, -193, -1047, 0, -8, 0, 213, 0, 0, 0, 20, 0,
    0, 0, -571, 0,
)


def spin_dot_matrix(n_sites, i, j):
    dim = 1 << n_sites
    quarter = Fraction(1, 4)
    half = Fraction(1, 2)
    mat = [[Fraction(0)] * dim for _ in range(dim)]
    for state in range(dim):
        bi = (state >> i) & 1
        bj = (state >> j) & 1
        mat[state][state] -= quarter
        swapped = state ^ ((bi ^ bj) << i) ^ ((bi ^ bj) << j)
        mat[state][swapped] += half
    return mat


def verify_psd_exact_rational(mat):
    n = len(mat)
    a = [row[:] for row in mat]
    used = [False] * n
    for _ in range(n):
        piv = -1
        for i in range(n):
            if not used[i] and a[i][i] != 0:
                if a[i][i] < 0:
                    return False
                piv = i
                break
        if piv == -1:
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j] and a[i][j] != 0:
                            return False
            return True
        used[piv] = True
        d = a[piv][piv]
        for i in range(n):
            if not used[i] and a[i][piv] != 0:
                factor = a[i][piv] / d
                for j in range(i, n):
                    if not used[j]:
                        val = a[i][j] - factor * a[piv][j]
                        a[i][j] = val
                        a[j][i] = val
    return True


def site_pos(site):
    n1, n2, n3, mu = site
    b = BASIS[mu]
    return (
        n1 * A1[0] + n2 * A2[0] + n3 * A3[0] + b[0],
        n1 * A1[1] + n2 * A2[1] + n3 * A3[1] + b[1],
        n1 * A1[2] + n2 * A2[2] + n3 * A3[2] + b[2],
    )


def verify_tiling_and_subgraphs():
    """Verify exact vertex-disjoint tiling of P / (M Z^3) and exact G_12 graph structure."""
    # 1. Verify M * ADJ_M == DET_M * I_3 in exact integer arithmetic
    for r in range(3):
        for c in range(3):
            s = sum(M_MAT[r][k] * ADJ_M[k][c] for k in range(3))
            assert s == (DET_M if r == c else 0)

    # 2. Verify all 16 * 12 = 192 sites occupy pairwise distinct equivalence classes mod M Z^3
    #    (n - n' in M Z^3 iff ADJ_M * (n - n') == 0 mod DET_M)
    seen_classes = set()
    assert len(CLUSTERS_12) == 16
    for cl in CLUSTERS_12:
        assert len(cl) == 12
        for n1, n2, n3, mu in cl:
            assert 0 <= mu < 4
            k0 = (ADJ_M[0][0] * n1 + ADJ_M[0][1] * n2 + ADJ_M[0][2] * n3) % DET_M
            k1 = (ADJ_M[1][0] * n1 + ADJ_M[1][1] * n2 + ADJ_M[1][2] * n3) % DET_M
            k2 = (ADJ_M[2][0] * n1 + ADJ_M[2][1] * n2 + ADJ_M[2][2] * n3) % DET_M
            key = (k0, k1, k2, mu)
            assert key not in seen_classes, f"Overlap at class {key}"
            seen_classes.add(key)

        # 3. Verify induced nearest-neighbor subgraph (dist^2 == 2 in R^3) equals CANON_EDGES
        coords = [site_pos(s) for s in cl]
        edges = tuple(
            (i, j)
            for i in range(12)
            for j in range(i + 1, 12)
            if sum((coords[i][d] - coords[j][d]) ** 2 for d in range(3)) == 2
        )
        assert edges == CANON_EDGES, "Cluster induced subgraph mismatch"

    assert len(seen_classes) == 4 * DET_M == 192


def non_crossing_matchings(pts):
    if not pts:
        return [()]
    first = pts[0]
    res = []
    for i in range(1, len(pts), 2):
        pair = (first, pts[i])
        for left in non_crossing_matchings(pts[1:i]):
            for right in non_crossing_matchings(pts[i + 1:]):
                res.append((pair,) + left + right)
    return res


def verify_singlet_energy_upper_bound():
    """Evaluate <psi_12 | H_12 | psi_12> / (12 <psi_12 | psi_12>) in exact integer arithmetic."""
    matchings = non_crossing_matchings(list(range(12)))
    assert len(matchings) == len(RUMER_WEIGHTS) == 132

    # Build S^z = 0 basis (dim = C(12, 6) = 924)
    states = [sum(1 << b for b in comb) for comb in combinations(range(12), 6)]
    st_idx = {s: i for i, s in enumerate(states)}
    psi = [0] * len(states)

    for weight, pairs in zip(RUMER_WEIGHTS, matchings):
        if weight == 0:
            continue
        for bits in range(64):
            st = 0
            sgn = 1
            for k, (a, b) in enumerate(pairs):
                if (bits >> k) & 1:
                    st |= 1 << a
                    sgn = -sgn
                else:
                    st |= 1 << b
            psi[st_idx[st]] += weight * sgn

    # Explicit belt-and-suspenders exact check that S^+ |psi> == 0 (hence S_tot^2 |psi> == 0)
    sp_acc = {}
    for idx_s, s in enumerate(states):
        c = psi[idx_s]
        if c == 0:
            continue
        for site in range(12):
            if not ((s >> site) & 1):
                ns = s | (1 << site)
                sp_acc[ns] = sp_acc.get(ns, 0) + c
    assert all(val == 0 for val in sp_acc.values()), "Trial state is not an exact SU(2) singlet!"

    # Exact integer norm squared and 4 * <psi | H_12 | psi> (4 * S_i.S_j has entries +1, -1, +2)
    norm_sq = sum(c * c for c in psi)
    assert norm_sq > 0
    num4 = 0
    for u, v in CANON_EDGES:
        for idx_s, s in enumerate(states):
            c = psi[idx_s]
            if c == 0:
                continue
            bu = (s >> u) & 1
            bv = (s >> v) & 1
            if bu == bv:
                num4 += c * c
            else:
                num4 -= c * c
                num4 += 2 * c * psi[st_idx[s ^ (1 << u) ^ (1 << v)]]

    e_per_site = Fraction(num4, 48 * norm_sq)
    hi = Fraction(-471216, 1000000)
    assert e_per_site <= hi, f"Energy {float(e_per_site)} > {float(hi)}"
    return hi


def main():
    # 1. Exact rational tetrahedron lower bound: H_tet + (3/2) I_16 >= 0
    h_tet = [[Fraction(0)] * 16 for _ in range(16)]
    for i in range(4):
        for j in range(i + 1, 4):
            sij = spin_dot_matrix(4, i, j)
            for r in range(16):
                for c in range(16):
                    h_tet[r][c] += sij[r][c]
    for r in range(16):
        h_tet[r][r] += Fraction(3, 2)
    assert verify_psd_exact_rational(h_tet)
    lo = Fraction(-3, 4)

    # 2. Exact tiling & 12-site Rumer singlet upper bound
    verify_tiling_and_subgraphs()
    hi = verify_singlet_energy_upper_bound()

    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))


if __name__ == "__main__":
    main()
