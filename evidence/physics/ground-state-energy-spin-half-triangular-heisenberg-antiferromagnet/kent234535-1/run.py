#!/usr/bin/env python3
"""Exact-integer certified enclosure for the ground-state energy per site e_0
of the spin-1/2 Heisenberg antiferromagnet on the triangular lattice.

Lower bound: e_0 >= -1193/2000 (= -0.5965) via a 12-site (4x3 parallelogram)
cluster decomposition with Z^2 x D_6 telescoping (2-body and disjoint 4-body
terms), exact integer C_2 x Z_2 block-diagonalization on S_z = 0, and exact
arbitrary-precision Python integer Gershgorin positivity certificates
Q^2 * M_b = L_b @ L_b.T + E_b with E_b strictly diagonally dominant.

Upper bound: e_0 <= -4727/10000 (= -0.4727) via an explicit exact-integer
total-spin-singlet (S_tot = 0) variational state on the 12-site 4x3 open
cluster tiled across the torus Lambda_L (12 | L), verified in exact Python
integer arithmetic ((4 S_tot^2) v = 0 and exact Rayleigh quotient).
"""

import json
from fractions import Fraction
import numpy as np

# Exact rational lower bound a = -1193/2000 = -5965/10000
LO_NUM = -5965
LO_DEN = 10000
LO_STR = "-1193/2000"

# Exact rational upper bound b = -4727/10000
HI_NUM = -4727
HI_DEN = 10000
HI_STR = "-4727/10000"

# 101 exact integer telescoping weights (scaled by D_TH = 10000)
D_TH = 10000
T_INT = [
    -2357, -1504, -1339, 1751, 1930, -1585, 1833, -2275, 2296, 3192,
    1571, 76, 74, 214, -386, 324, -164, 746, -169, -305,
    -262, -121, 442, 573, 696, -1382, -465, 963, 346, 184,
    369, 497, -528, -824, -264, -870, 186, 77, -182, 116,
    203, -337, 91, 892, 329, -40, -1537, 610, -875, 169,
    473, 408, 534, 509, -410, -391, 365, 220, 164, 276,
    -571, 508, 140, -8, -128, 67, 267, -29, -26, -173,
    283, -256, 13, 368, 564, -256, -279, 954, -780, 408,
    -1565, 229, 709, 658, -441, 399, -415, -278, 1040, 64,
    -409, 109, 108, 372, 31, 286, 107, 353, -255, 310, 26,
]


def dist2(p1, p2):
    dx = p1[0] - p2[0]
    dy = p1[1] - p2[1]
    return dx * dx + dy * dy + dx * dy


def d6_all(x, y):
    res = []
    cx, cy = x, y
    for _ in range(6):
        res.append((cx, cy))
        cx, cy = -cy, cx + cy
    cx, cy = y, x
    for _ in range(6):
        res.append((cx, cy))
        cx, cy = -cy, cx + cy
    return res


def canon_bond_set(sites, bonds):
    pts = [sites[u] for b in bonds for u in b]
    best = None
    for g in range(12):
        tpts = [d6_all(x, y)[g] for x, y in pts]
        m = min(tpts)
        sh = [(p[0] - m[0], p[1] - m[1]) for p in tpts]
        bs = tuple(sorted(tuple(sorted((sh[2 * k], sh[2 * k + 1]))) for k in range(len(bonds))))
        if best is None or bs < best:
            best = bs
    return best


def apply_perm(s, p, n):
    res = 0
    for i in range(n):
        if (s >> i) & 1:
            res |= (1 << p[i])
    return res


def add_B(M, states, st_idx, u, v, coeff):
    """Add coeff * (4 S_u . S_v) in exact integers."""
    bu, bv = 1 << u, 1 << v
    bflip = bu | bv
    for idx, s in enumerate(states):
        if bool(s & bu) == bool(s & bv):
            M[idx, idx] += coeff
        else:
            M[idx, idx] -= coeff
            M[idx, st_idx[s ^ bflip]] += 2 * coeff


def add_BB(M, states, st_idx, e1, e2, coeff):
    """Add coeff * (4 S_{u1}.S_{v1})(4 S_{u2}.S_{v2}) for disjoint bonds e1, e2."""
    u1, v1 = e1
    u2, v2 = e2
    assert len({u1, v1, u2, v2}) == 4
    bu1, bv1 = 1 << u1, 1 << v1
    bu2, bv2 = 1 << u2, 1 << v2
    bf1 = bu1 | bv1
    bf2 = bu2 | bv2
    for idx, s in enumerate(states):
        eq1 = (bool(s & bu1) == bool(s & bv1))
        eq2 = (bool(s & bu2) == bool(s & bv2))
        if eq1 and eq2:
            M[idx, idx] += coeff
        elif eq1 and not eq2:
            M[idx, idx] -= coeff
            M[idx, st_idx[s ^ bf2]] += 2 * coeff
        elif not eq1 and eq2:
            M[idx, idx] -= coeff
            M[idx, st_idx[s ^ bf1]] += 2 * coeff
        else:
            M[idx, idx] += coeff
            M[idx, st_idx[s ^ bf1]] -= 2 * coeff
            M[idx, st_idx[s ^ bf2]] -= 2 * coeff
            M[idx, st_idx[s ^ bf1 ^ bf2]] += 4 * coeff


def gen_noncrossing(verts):
    if not verts:
        yield ()
        return
    v0 = verts[0]
    for k in range(1, len(verts), 2):
        vk = verts[k]
        for pl in gen_noncrossing(verts[1:k]):
            for pr in gen_noncrossing(verts[k + 1:]):
                yield ((v0, vk),) + pl + pr


def certify_lower_bound(sites, states, st_idx, rot180, nn_bonds):
    n = len(sites)
    dim = len(states)
    mask = (1 << n) - 1
    C2 = [list(range(n)), rot180]

    # Build telescoping operator definitions (all Z^2 x D_6 orbit differences)
    tele_defs = []

    by_lat2 = {}
    seen2 = set()
    for i in range(n):
        for j in range(i + 1, n):
            orb = tuple(sorted(set(tuple(sorted((g[i], g[j]))) for g in C2)))
            if orb in seen2:
                continue
            seen2.add(orb)
            lat = canon_bond_set(sites, ((i, j),))
            by_lat2.setdefault(lat, []).append(orb)
    for lat, orbs in sorted(by_lat2.items()):
        if len(orbs) >= 2:
            for k in range(1, len(orbs)):
                # Verify exact lattice equivalence of both orbits
                for b in orbs[k]:
                    assert canon_bond_set(sites, (b,)) == lat
                for b in orbs[0]:
                    assert canon_bond_set(sites, (b,)) == lat
                tele_defs.append(("2", orbs[k], orbs[0]))

    by_lat4 = {}
    seen4 = set()
    for a in range(len(nn_bonds)):
        e1 = nn_bonds[a]
        for b in range(a + 1, len(nn_bonds)):
            e2 = nn_bonds[b]
            if len({e1[0], e1[1], e2[0], e2[1]}) < 4:
                continue
            orb = tuple(sorted(set(
                tuple(sorted((
                    tuple(sorted((g[e1[0]], g[e1[1]]))),
                    tuple(sorted((g[e2[0]], g[e2[1]]))),
                )))
                for g in C2
            )))
            if orb in seen4:
                continue
            seen4.add(orb)
            lat = canon_bond_set(sites, (e1, e2))
            by_lat4.setdefault(lat, []).append(orb)
    for lat, orbs in sorted(by_lat4.items()):
        if len(orbs) >= 2:
            for k in range(1, len(orbs)):
                for bp in orbs[k]:
                    assert canon_bond_set(sites, bp) == lat
                for bp in orbs[0]:
                    assert canon_bond_set(sites, bp) == lat
                tele_defs.append(("4", orbs[k], orbs[0]))

    assert len(tele_defs) == len(T_INT)

    # Common integer multiplier W = 23 * 16 * 2 * D_TH = 736 * D_TH
    # W * H0 = 24 * D_TH * sum_{e in nn_bonds} (4 S_e1 . S_e2)
    # W * (-a * I) = -736 * LO_NUM * I  (since a = LO_NUM / D_TH)
    assert len(nn_bonds) == 23
    assert LO_DEN == D_TH
    M_full = np.zeros((dim, dim), dtype=np.int64)
    c_H0 = 24 * D_TH
    for (u, v) in nn_bonds:
        add_B(M_full, states, st_idx, u, v, c_H0)
    for idx in range(dim):
        M_full[idx, idx] += (-736 * LO_NUM)

    for tk, (kind, orb1, orb0) in zip(T_INT, tele_defs):
        if tk == 0:
            continue
        if kind == "2":
            assert 184 % len(orb1) == 0 and 184 % len(orb0) == 0
            f1 = (184 // len(orb1)) * tk
            f0 = (184 // len(orb0)) * tk
            for (u, v) in orb1:
                add_B(M_full, states, st_idx, u, v, f1)
            for (u, v) in orb0:
                add_B(M_full, states, st_idx, u, v, -f0)
        else:
            assert 46 % len(orb1) == 0 and 46 % len(orb0) == 0
            f1 = (46 // len(orb1)) * tk
            f0 = (46 // len(orb0)) * tk
            for (e1, e2) in orb1:
                add_BB(M_full, states, st_idx, e1, e2, f1)
            for (e1, e2) in orb0:
                add_BB(M_full, states, st_idx, e1, e2, -f0)

    # Verify exact symmetry and C_2 x Z_2 invariance of M_full
    r_idx = np.array([st_idx[apply_perm(s, rot180, n)] for s in states], dtype=np.int64)
    sf_idx = np.array([st_idx[s ^ mask] for s in states], dtype=np.int64)
    assert np.array_equal(M_full, M_full.T), "M_full is not symmetric"
    assert np.array_equal(M_full[r_idx][:, r_idx], M_full), "M_full not C_2 invariant"
    assert np.array_equal(M_full[sf_idx][:, sf_idx], M_full), "M_full not spin-flip invariant"

    # Build unnormalized exact integer orthogonal bases for the 4 C_2 x Z_2 irreps
    V_blocks = {}
    for rs, rn in [(1, "e"), (-1, "o")]:
        for sfs, sfn in [(1, "+"), (-1, "-")]:
            seen = set()
            cols = []
            for i in range(dim):
                if i in seen:
                    continue
                j0 = i
                j1 = int(r_idx[i])
                j2 = int(sf_idx[i])
                j3 = int(sf_idx[j1])
                seen.update([j0, j1, j2, j3])
                v = np.zeros(dim, dtype=np.int64)
                v[j0] += 1
                v[j1] += rs
                v[j2] += sfs
                v[j3] += rs * sfs
                if np.any(v != 0):
                    g = int(np.gcd.reduce(np.abs(v)))
                    cols.append(v // g)
            V_blocks[f"{rn}{sfn}"] = np.column_stack(cols)

    # Verify completeness and mutual orthogonality of the 4 integer blocks
    blk_names = list(V_blocks.keys())
    assert sum(V_blocks[k].shape[1] for k in blk_names) == dim
    for i, k1 in enumerate(blk_names):
        G = V_blocks[k1].T @ V_blocks[k1]
        assert np.array_equal(G, np.diag(np.diag(G))) and np.all(np.diag(G) > 0)
        for k2 in blk_names[i + 1:]:
            assert not np.any(V_blocks[k1].T @ V_blocks[k2])

    # Certify each block M_b = V_b^T M_full V_b > 0 via exact Python integer Gershgorin certificate
    Q = 1000
    for k in blk_names:
        V = V_blocks[k]
        Mb = V.T @ M_full @ V
        Mb_f = Mb.astype(np.float64)
        lmin = float(np.linalg.eigvalsh(Mb_f)[0])
        delta = 0.5 * lmin
        assert delta > 0.0, f"Block {k} not positive definite (lmin={lmin})"
        L_f = np.linalg.cholesky(Mb_f - delta * np.eye(Mb.shape[0]))
        L_int = np.rint(Q * L_f).astype(np.int64)

        # Exact arbitrary-precision Python int verification:
        # E_b = Q^2 * M_b - L_int @ L_int.T must be strictly diagonally dominant!
        Mb_obj = Mb.astype(object)
        L_obj = L_int.astype(object)
        E_obj = (Q * Q) * Mb_obj - (L_obj @ L_obj.T)
        d = Mb.shape[0]
        min_margin = None
        for i in range(d):
            diag = E_obj[i, i]
            off = sum(abs(E_obj[i, j]) for j in range(d) if j != i)
            margin = diag - off
            if min_margin is None or margin < min_margin:
                min_margin = margin
        assert min_margin > 0, f"Block {k} exact Gershgorin failed (margin={min_margin})"
        print(f"Lower-bound block {k} (dim={d}): CERTIFIED PD (exact int Gershgorin min_margin={min_margin})")

    lo = Fraction(LO_NUM, LO_DEN)
    assert lo == Fraction(LO_STR)
    return lo


def certify_upper_bound(sites, states, st_idx, nn_bonds):
    n = len(sites)
    dim = len(states)
    pairings = list(gen_noncrossing(list(range(n))))
    assert len(pairings) == 132

    R_mat = np.zeros((dim, len(pairings)), dtype=np.int64)
    for p_i, pairs in enumerate(pairings):
        for idx, s in enumerate(states):
            ok = True
            sgn = 1
            for (u, v) in pairs:
                bu = (s >> u) & 1
                bv = (s >> v) & 1
                if bu == bv:
                    ok = False
                    break
                if bu == 1:
                    sgn = -sgn
            if ok:
                R_mat[idx, p_i] = sgn

    H4_open = np.zeros((dim, dim), dtype=np.int64)
    for (u, v) in nn_bonds:
        add_B(H4_open, states, st_idx, u, v, 1)

    G_R = (R_mat.T @ R_mat).astype(np.float64)
    H_R = (R_mat.T @ H4_open @ R_mat).astype(np.float64)
    L_G = np.linalg.cholesky(G_R)
    invL = np.linalg.inv(L_G)
    _, vec = np.linalg.eigh(invL @ H_R @ invL.T)
    c_opt = invL.T @ vec[:, 0]
    c_opt /= np.max(np.abs(c_opt))
    c_int = np.rint(c_opt * 1000).astype(np.int64)
    v0 = R_mat @ c_int

    # Exact arbitrary-precision Python int verification that (4 S_tot^2) v0 == 0
    v0_list = [int(x) for x in v0]
    assert any(x != 0 for x in v0_list)
    S2_4_v0 = [3 * n * x for x in v0_list]
    for i in range(n):
        for j in range(i + 1, n):
            bu, bv = 1 << i, 1 << j
            bflip = bu | bv
            for idx, s in enumerate(states):
                vi = v0_list[idx]
                if vi == 0:
                    continue
                if bool(s & bu) == bool(s & bv):
                    S2_4_v0[idx] += 2 * vi
                else:
                    S2_4_v0[idx] -= 2 * vi
                    S2_4_v0[st_idx[s ^ bflip]] += 4 * vi
    assert all(x == 0 for x in S2_4_v0), "Variational trial vector is not an exact S_tot=0 singlet"

    v0_obj = np.array(v0_list, dtype=object)
    num = int(v0_obj @ (H4_open.astype(object) @ v0_obj))
    den = int(48 * (v0_obj @ v0_obj))
    exact_ub = Fraction(num, den)
    hi = Fraction(HI_NUM, HI_DEN)
    assert exact_ub <= hi
    assert hi == Fraction(HI_STR)
    print(f"Upper-bound 4x3 S=0 singlet: CERTIFIED e_0 <= {exact_ub} <= {HI_STR}")
    return hi


def main():
    sites = [(x, y) for x in range(4) for y in range(3)]
    n = len(sites)
    s_idx = {s: i for i, s in enumerate(sites)}
    rot180 = [s_idx[(3 - x, 2 - y)] for (x, y) in sites]
    states = [s for s in range(1 << n) if bin(s).count("1") == n // 2]
    st_idx = {s: i for i, s in enumerate(states)}
    nn_bonds = [(i, j) for i in range(n) for j in range(i + 1, n) if dist2(sites[i], sites[j]) == 1]

    lo = certify_lower_bound(sites, states, st_idx, rot180, nn_bonds)
    hi = certify_upper_bound(sites, states, st_idx, nn_bonds)
    assert lo <= hi
    print(json.dumps({"interval": [LO_STR, HI_STR]}))


if __name__ == "__main__":
    main()
