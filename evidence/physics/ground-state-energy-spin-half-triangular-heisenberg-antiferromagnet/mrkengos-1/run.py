#!/usr/bin/env python3
"""Certified rational enclosure for the spin-1/2 triangular-lattice Heisenberg
antiferromagnet ground-state energy per site e_0.

Lower bound (thermodynamic limit):
    Let C be the 10-site triangle of side 4 on the triangular lattice:
        V(C) = {(i, j) : i >= 0, j >= 0, i + j <= 3}.
    C contains exactly k = 6 nearest-neighbour bonds in each of the three
    lattice directions (1, 0), (0, 1), and (1, -1) (18 bonds total).
    Summing H_C over all L^2 translates on the L x L torus Lambda_L counts
    every bond of Lambda_L exactly k = 6 times, so
        H_L = (1/6) * sum_{x in Lambda_L} H_C(x)
        => e_0 = lim_{L->inf} E_0(L)/L^2 >= lambda_min(H_C) / 6.

    Since H_C conserves total S_z and is invariant under spin inversion
    (S_z -> -S_z), it suffices to certify 4*H_C >= lam_lb * I on each sector
    n_up in {5, 6, 7, 8, 9, 10} (dimensions 252, 210, 120, 45, 10, 1).
    In each sector we compute a floating-point Cholesky factor R of
    (4*H_C - s*I), round R to an exact integer matrix R_int / S, and verify
    the exact integer residual M = S^2 (4*H_C - s*I) - R_int^T R_int via
    Gershgorin's circle theorem in 100% exact integer / Fraction arithmetic.

Upper bound (thermodynamic limit):
    Tile the L x L triangular torus (for L divisible by 4) with L^2 / 8
    disjoint 2 x 4 open parallelograms, and form the product state
    |Psi_L> = bigotimes |psi>, where |psi> is an exact integer vector in the
    S_z = 0 sector of the 8-site parallelogram approximating its spin-singlet
    ground state. We explicitly verify <psi| S_i^z |psi> = 0 in exact integer
    arithmetic for all 8 sites i (and <psi| S_i^x |psi> = <psi| S_i^y |psi> = 0
    identically since |psi> has definite S_z = 0). Thus every inter-cluster
    bond has exact expectation value 0 in |Psi_L>, certifying
        e_0 <= <psi| H_{2x4} |psi> / (8 * <psi|psi>)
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
            bu = (state >> u) & 1
            bv = (state >> v) & 1
            if bu == bv:
                diag += 1
            else:
                diag -= 1
                flipped = state ^ (1 << u) ^ (1 << v)
                c = idx[flipped]
                mat[r][c] += 2
        mat[r][r] += diag
    return basis, mat


def certify_lower_bound_triangle10() -> Fraction:
    """Certify e_0 >= lambda_min(H_C) / 6 using the 10-site triangle of side 4."""
    verts = [(i, j) for i in range(4) for j in range(4 - i)]
    vidx = {v: k for k, v in enumerate(verts)}
    assert len(verts) == 10

    dirs = [(1, 0), (0, 1), (1, -1)]
    edges: list[tuple[int, int]] = []
    dir_counts = [0, 0, 0]
    for d_i, (di, dj) in enumerate(dirs):
        for i, j in verts:
            nb = (i + di, j + dj)
            if nb in vidx:
                edges.append((vidx[(i, j)], vidx[nb]))
                dir_counts[d_i] += 1
    assert dir_counts == [6, 6, 6], f"Expected 6 bonds per direction, got {dir_counts}"

    global_min_4h = None
    scale_r = 10**6
    s2 = scale_r * scale_r

    for n_up in (5, 6, 7, 8, 9, 10):
        _, mat = build_heisenberg_sector(10, edges, n_up)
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

    # mat = 4 * H_C and k = 6 bonds per direction => divide by 4 * 6 = 24
    return global_min_4h / 24


def certify_upper_bound_2x4() -> Fraction:
    """Certify e_0 <= <psi| H_{2x4} |psi> / (8 * <psi|psi>) on the 2 x 4
    open triangular parallelogram tile.
    """
    verts = [(i, j) for i in range(2) for j in range(4)]
    vidx = {v: k for k, v in enumerate(verts)}
    dirs = [(1, 0), (0, 1), (1, -1)]
    edges: list[tuple[int, int]] = []
    for di, dj in dirs:
        for i, j in verts:
            nb = (i + di, j + dj)
            if nb in vidx:
                edges.append((vidx[(i, j)], vidx[nb]))

    basis, mat = build_heisenberg_sector(8, edges, n_up=4)
    dim = len(basis)
    a_np = np.array(mat, dtype=np.float64)
    _, vecs = np.linalg.eigh(a_np)
    gs = vecs[:, 0]

    # Enforce exact spin-flip symmetry (state <-> state ^ 0xFF) so <S_i^z> = 0
    idx = {s: i for i, s in enumerate(basis)}
    scale = 10**6
    # Check whether gs is spin-flip even or odd
    dot_sf = sum(gs[i] * gs[idx[s ^ 0xFF]] for i, s in enumerate(basis))
    sf_sign = 1 if dot_sf >= 0 else -1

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

    # mat = 4 * H_{2x4} and 8 sites => divide by 4 * 8 = 32
    return Fraction(energy_num, 32 * norm2)


def main() -> None:
    lo = certify_lower_bound_triangle10()
    hi = certify_upper_bound_2x4()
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
