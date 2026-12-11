#!/usr/bin/env python3
"""Certified rational enclosure for the spin-1/2 pyrochlore-lattice Heisenberg
antiferromagnet ground-state energy per site e_0.

Pyrochlore lattice convention:
    FCC Bravais lattice with primitive vectors a1 = (0,1,1), a2 = (1,0,1),
    a3 = (1,1,0), and 4 basis sites per unit cell:
        0: (0,0,0),  1: (0,1/2,1/2),  2: (1/2,0,1/2),  3: (1/2,1/2,0).
    In each unit cell R = (n1, n2, n3):
      - Up-tetrahedron at R:   { (R,0), (R,1), (R,2), (R,3) }         (6 bonds)
      - Down-tetrahedron at R: { (R,0), (R-a1,1), (R-a2,2), (R-a3,3) } (6 bonds)
    Every site belongs to 1 up-tetrahedron and 1 down-tetrahedron; every bond
    belongs to exactly 1 tetrahedron (4 sites and 12 bonds per unit cell).

Lower bound (thermodynamic limit):
    Let C be the 7-site double-tetrahedron centered at (R, 0), consisting of
    the up-tetrahedron at R and the down-tetrahedron at R sharing vertex (R, 0)
    (7 sites, 12 bonds). Summing H_C over all N_cell FCC unit cells counts
    every up-tetrahedron once and every down-tetrahedron once:
        H = sum_R H_C(R)  =>  e_0 = lim E_0 / (4 N_cell) >= lambda_min(H_C) / 4.

    We certify 4 * H_C >= lam_lb * I across all S_z sectors n_up in {4, 5, 6, 7}
    (dimensions 35, 21, 7, 1) via exact integer Cholesky-Gershgorin verification.

Upper bound (thermodynamic limit):
    Tile the periodic L x L x L FCC supercell (L even) with L^3 / 2 disjoint
    2 x 1 x 1 unit-cell patches (8 sites: cells (0,0,0) and (1,0,0), 13 internal
    bonds) and form the product state |Psi> = bigotimes |psi>, where |psi> is an
    exact integer vector in the S_z = 0 sector of the 8-site patch. We explicitly
    verify <psi| S_i^z |psi> = 0 in exact integer arithmetic for all 8 sites
    (and <psi| S_i^x |psi> = <psi| S_i^y |psi> = 0 identically since |psi> has
    definite S_z = 0). Thus every inter-patch bond has exact expectation value 0,
    certifying
        e_0 <= <psi| H_{2x1x1} |psi> / (8 * <psi|psi>)
    in exact Fraction arithmetic.
"""

from fractions import Fraction
import json
import numpy as np


def build_heisenberg_sector(
    n_sites: int,
    edges: list[tuple[int, int]],
    n_up: int,
) -> tuple[list[int], list[list[int]]]:
    """Build exact integer matrix 4 * sum_{(u,v)} (S_u . S_v) in the sector
    with n_up spins up (out of n_sites).
    """
    basis = [s for s in range(1 << n_sites) if s.bit_count() == n_up]
    idx = {s: i for i, s in enumerate(basis)}
    dim = len(basis)
    mat = [[0] * dim for _ in range(dim)]

    for r, state in enumerate(basis):
        diag = 0
        for u, v in edges:
            if ((state >> u) & 1) == ((state >> v) & 1):
                diag += 1
            else:
                diag -= 1
                c = idx[state ^ (1 << u) ^ (1 << v)]
                mat[r][c] += 2
        mat[r][r] += diag
    return basis, mat


def certify_lower_bound_double_tet() -> Fraction:
    """Certify e_0 >= lambda_min(H_C) / 4 using the 7-site double-tetrahedron
    (up-tetrahedron {0,1,2,3} and down-tetrahedron {0,4,5,6}, 12 bonds).
    """
    tets = [(0, 1, 2, 3), (0, 4, 5, 6)]
    edges: list[tuple[int, int]] = []
    for tet in tets:
        for a in range(4):
            for b in range(a + 1, 4):
                edges.append((tet[a], tet[b]))
    assert len(edges) == 12

    global_min_4h = None
    scale_r = 10**6
    s2 = scale_r * scale_r

    for n_up in (4, 5, 6, 7):
        _, mat = build_heisenberg_sector(7, edges, n_up)
        dim = len(mat)
        a_np = np.array(mat, dtype=np.float64)
        lam_min_f = float(np.linalg.eigvalsh(a_np)[0])

        shift_den = 10000
        shift_num = int(np.floor((lam_min_f - 1e-4) * shift_den))
        b_np = a_np - (shift_num / shift_den) * np.eye(dim)
        r_np = np.linalg.cholesky(b_np).T

        r_int = [[int(round(r_np[i, j] * scale_r)) for j in range(dim)] for i in range(dim)]
        r_obj = np.array(r_int, dtype=object)
        rtr = r_obj.T @ r_obj

        gersh_min = None
        for i in range(dim):
            diag_m = shift_den * s2 * mat[i][i] - shift_num * s2 - shift_den * int(rtr[i, i])
            off_sum = 0
            for j in range(dim):
                if j != i:
                    mij = shift_den * s2 * mat[i][j] - shift_den * int(rtr[i, j])
                    off_sum += abs(mij)
            lb = diag_m - off_sum
            if gersh_min is None or lb < gersh_min:
                gersh_min = lb

        sector_lb = Fraction(shift_num, shift_den) + Fraction(gersh_min, shift_den * s2)
        if global_min_4h is None or sector_lb < global_min_4h:
            global_min_4h = sector_lb

    # mat = 4 * H_C and 4 sites per unit cell => divide by 4 * 4 = 16
    return global_min_4h / 16


def certify_upper_bound_patch8() -> Fraction:
    """Certify e_0 <= <psi| H_{2x1x1} |psi> / (8 * <psi|psi>) on a 2 x 1 x 1
    FCC unit-cell patch (8 sites).
    """
    verts = [(n1, 0, 0, b) for n1 in (0, 1) for b in range(4)]
    vidx = {v: k for k, v in enumerate(verts)}
    assert len(verts) == 8

    # Collect all pyrochlore bonds whose both endpoints lie in the 2 x 1 x 1 patch
    edge_set: set[tuple[int, int]] = set()
    for n1 in (-1, 0, 1, 2):
        up_tet = [(n1, 0, 0, 0), (n1, 0, 0, 1), (n1, 0, 0, 2), (n1, 0, 0, 3)]
        down_tet = [(n1, 0, 0, 0), (n1 - 1, 0, 0, 1), (n1, -1, 0, 2), (n1, 0, -1, 3)]
        for tet in (up_tet, down_tet):
            for a in range(4):
                for b in range(a + 1, 4):
                    if tet[a] in vidx and tet[b] in vidx:
                        u, v = vidx[tet[a]], vidx[tet[b]]
                        if u > v:
                            u, v = v, u
                        edge_set.add((u, v))
    edges = sorted(edge_set)

    basis, mat = build_heisenberg_sector(8, edges, n_up=4)
    dim = len(basis)
    a_np = np.array(mat, dtype=np.float64)
    _, vecs = np.linalg.eigh(a_np)
    gs = vecs[:, 0]

    idx = {s: i for i, s in enumerate(basis)}
    dot_sf = sum(gs[i] * gs[idx[s ^ 0xFF]] for i, s in enumerate(basis))
    sf_sign = 1 if dot_sf >= 0 else -1

    scale = 10**6
    psi = [0] * dim
    for i, s in enumerate(basis):
        j = idx[s ^ 0xFF]
        if i <= j:
            val = int(round(0.5 * (gs[i] + sf_sign * gs[j]) * scale))
            psi[i] = val
            psi[j] = sf_sign * val

    for site in range(8):
        sz_exp = 0
        for i, s in enumerate(basis):
            sign = 1 if ((s >> site) & 1) else -1
            sz_exp += sign * psi[i] * psi[i]
        assert sz_exp == 0, f"Nonzero <S_{site}^z> = {sz_exp}"

    norm2 = sum(c * c for c in psi)
    assert norm2 > 0
    energy_num = 0
    for i in range(dim):
        ci = psi[i]
        if ci == 0:
            continue
        row = mat[i]
        row_dot = 0
        for j in range(dim):
            if row[j] != 0:
                row_dot += row[j] * psi[j]
        energy_num += ci * row_dot

    # mat = 4 * H_{2x1x1} and 8 sites => divide by 4 * 8 = 32
    return Fraction(energy_num, 32 * norm2)


def main() -> None:
    lo = certify_lower_bound_double_tet()
    hi = certify_upper_bound_patch8()
    assert lo < hi
    out = {
        "interval": [
            f"{lo.numerator}/{lo.denominator}",
            f"{hi.numerator}/{hi.denominator}",
        ]
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
