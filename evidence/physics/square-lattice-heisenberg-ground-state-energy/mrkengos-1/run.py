#!/usr/bin/env python3
"""Certified rational enclosure for the spin-1/2 square-lattice Heisenberg
antiferromagnet ground-state energy per site epsilon_0.

Lower bound (thermodynamic limit):
    Decompose H_L on the L x L torus as an exact sum of L^2 translates of a
    weighted 3 x 3 cluster Hamiltonian H_C:
        H_L = sum_{x in Lambda_L} H_C(x),
    where the 4 inner bonds (touching the center of the 3 x 3 cluster) carry
    weight alpha = 2/5 and the 8 outer perimeter bonds carry weight beta = 1/20.
    Every horizontal (resp. vertical) bond of Lambda_L appears in 2 translates as
    an inner bond and 4 translates as an outer bond, and 2*alpha + 4*beta = 1.
    Hence epsilon_0 = lim_{L->inf} E_0(L)/L^2 >= lambda_min(H_C).

    Since H_C conserves total S_z and is invariant under spin inversion
    (S_z -> -S_z), it suffices to certify H_C - E_lo * I >= 0 on each sector
    S_z in {1/2, 3/2, 5/2, 7/2, 9/2} (dimensions 126, 84, 36, 9, 1).
    For each sector, we compute a floating-point Cholesky factor R of
    (H_C - E_try * I), round R to an exact integer matrix R_int / S, and
    compute the exact integer residual
        M = S^2 * (H_C - E_try * I) - R_int^T R_int.
    By Gershgorin's circle theorem,
        lambda_min(H_C) >= E_try + min_i (M_{ii} - sum_{j != i} |M_{ij}|) / S^2,
    evaluated in 100% exact integer / Fraction arithmetic.

Upper bound (thermodynamic limit):
    Tile the L x L torus (for L a multiple of 4) with L^2 / 8 disjoint 2 x 4
    rectangular clusters, and form the product state |Psi_L> = bigotimes |psi>
    where |psi> is an exact integer vector in the S_z = 0 sector of the 8-site
    cluster approximating its spin-singlet ground state. We verify in exact
    integer arithmetic that <psi| S_i^alpha |psi> = 0 for every site i = 0..7
    and every component alpha in {x, y, z}. Consequently, every inter-cluster
    bond has exact expectation value 0 in |Psi_L>, so
        epsilon_0 <= <psi| H_{2x4} |psi> / (8 * <psi|psi>),
    evaluated in exact Fraction arithmetic.
"""

from fractions import Fraction
import json
import numpy as np


def build_heisenberg_sector(
    n_sites: int,
    weighted_edges: list[tuple[int, int, int]],
    n_up: int,
) -> tuple[list[int], list[list[int]]]:
    """Build exact integer matrix 4 * sum w_e (S_i . S_j) in the sector with
    n_up spins up (out of n_sites).

    Since 4 (S_i . S_j) = sigma_i^z sigma_j^z + 2 (S_i^+ S_j^- + S_i^- S_j^+),
    all matrix entries are integers when edge weights w_e are integers.
    """
    basis = [s for s in range(1 << n_sites) if s.bit_count() == n_up]
    idx = {s: i for i, s in enumerate(basis)}
    dim = len(basis)
    mat = [[0] * dim for _ in range(dim)]

    for r, state in enumerate(basis):
        diag = 0
        for u, v, w in weighted_edges:
            bu = (state >> u) & 1
            bv = (state >> v) & 1
            if bu == bv:
                diag += w
            else:
                diag -= w
                flipped = state ^ (1 << u) ^ (1 << v)
                c = idx[flipped]
                mat[r][c] += 2 * w
        mat[r][r] += diag
    return basis, mat


def certify_lower_bound_3x3() -> Fraction:
    """Certify a thermodynamic-limit lower bound on epsilon_0 via the weighted
    3 x 3 cluster decomposition (alpha = 2/5 inner, beta = 1/20 outer).

    We scale H_C by 80 so that:
      - 80 * alpha * (S_i . S_j) = 32 * (S_i . S_j) = 8 * [4 (S_i . S_j)]  (w = 8)
      - 80 * beta  * (S_i . S_j) =  4 * (S_i . S_j) = 1 * [4 (S_i . S_j)]  (w = 1)
    Thus A_int = 80 * H_C has exact integer entries.
    """
    # 3 x 3 grid indexed 0..8:
    #   0 1 2
    #   3 4 5
    #   6 7 8
    # Center is 4. Inner bonds touch 4; outer bonds are the 8 perimeter bonds.
    inner_edges = [(1, 4), (3, 4), (4, 5), (4, 7)]
    outer_edges = [(0, 1), (1, 2), (0, 3), (2, 5), (3, 6), (5, 8), (6, 7), (7, 8)]
    weighted_edges = [(u, v, 8) for u, v in inner_edges] + [
        (u, v, 1) for u, v in outer_edges
    ]

    # Check all sectors with n_up in {5, 6, 7, 8, 9} (by spin-flip symmetry,
    # n_up = 4, 3, 2, 1, 0 have identical spectra).
    global_min_scaled = None
    scale_r = 10**6  # integer scaling for Cholesky factor R

    for n_up in (5, 6, 7, 8, 9):
        _, mat = build_heisenberg_sector(9, weighted_edges, n_up)
        dim = len(mat)
        a_np = np.array(mat, dtype=np.float64)
        eigs = np.linalg.eigvalsh(a_np)
        lam_min_f = float(eigs[0])

        # Shift slightly below lam_min_f so A_shifted is strictly positive definite
        shift_num = int(np.floor((lam_min_f - 1e-4) * 10000))
        shift_den = 10000
        # Work with exact integer matrix B = shift_den * A - shift_num * I
        # and Cholesky factor R of B / shift_den
        b_np = a_np - (shift_num / shift_den) * np.eye(dim)
        l_np = np.linalg.cholesky(b_np)  # lower triangular: l_np @ l_np.T ~ b_np
        r_np = l_np.T  # upper triangular: r_np.T @ r_np ~ b_np

        # Round r_np to exact integers divided by scale_r
        r_int = [[int(round(r_np[i, j] * scale_r)) for j in range(dim)] for i in range(dim)]

        # Exact integer verification:
        #   M = shift_den * scale_r^2 * A - shift_num * scale_r^2 * I - shift_den * (R_int^T R_int)
        # Then M / (shift_den * scale_r^2) = (A - (shift_num/shift_den) I) - (R_int/scale_r)^T (R_int/scale_r).
        # Compute R_int^T R_int using exact Python integers (or object dtype).
        r_obj = np.array(r_int, dtype=object)
        rtr = r_obj.T @ r_obj

        s2 = scale_r * scale_r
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

        # Certified lower bound on lambda_min(A_int):
        sector_lb = Fraction(shift_num, shift_den) + Fraction(gersh_min, shift_den * s2)
        if global_min_scaled is None or sector_lb < global_min_scaled:
            global_min_scaled = sector_lb

    # Divide by 80 to convert from A_int = 80 * H_C back to H_C
    return global_min_scaled / 80


def certify_upper_bound_2x4() -> Fraction:
    """Certify a thermodynamic-limit upper bound on epsilon_0 via an exact
    2 x 4 cluster singlet product state.
    """
    # 2 x 4 grid indexed 0..7:
    #   0 1 2 3
    #   4 5 6 7
    edges = [
        (0, 1), (1, 2), (2, 3),
        (4, 5), (5, 6), (6, 7),
        (0, 4), (1, 5), (2, 6), (3, 7),
    ]
    weighted_edges = [(u, v, 1) for u, v in edges]
    basis, mat = build_heisenberg_sector(8, weighted_edges, n_up=4)
    dim = len(basis)

    # Find approximate ground-state eigenvector in float
    a_np = np.array(mat, dtype=np.float64)
    _, vecs = np.linalg.eigh(a_np)
    gs = vecs[:, 0]

    # Enforce exact spin-flip symmetry (state <-> state ^ 0xFF) so that
    # <psi| S_i^z |psi> = 0 holds identically; and since |psi> is in the S_z = 0
    # sector, <psi| S_i^x |psi> = <psi| S_i^y |psi> = 0 holds identically too.
    idx = {s: i for i, s in enumerate(basis)}
    scale = 10**6
    psi = [0] * dim
    for i, s in enumerate(basis):
        sf = s ^ 0xFF
        j = idx[sf]
        if i <= j:
            # Ground state of bipartite even-size Heisenberg cluster is spin-flip even
            val = int(round(0.5 * (gs[i] + gs[j]) * scale))
            psi[i] = val
            psi[j] = val

    # Explicitly verify <psi| S_i^z |psi> = 0 for every site i = 0..7 in exact integers.
    # (S_i^x and S_i^y change total S_z by +/- 1, so their expectation values in
    # any S_z = 0 state are identically 0.)
    for site in range(8):
        sz_exp = 0
        for i, s in enumerate(basis):
            sign = 1 if ((s >> site) & 1) else -1
            sz_exp += sign * psi[i] * psi[i]
        assert sz_exp == 0, f"Nonzero <S_{site}^z> = {sz_exp}"

    # Compute exact Rayleigh quotient <psi| H_{2x4} |psi> / (8 * <psi|psi>).
    # Remember mat = 4 * H_{2x4}, so divide by 4 * 8 = 32.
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

    return Fraction(energy_num, 32 * norm2)


def main() -> None:
    lo = certify_lower_bound_3x3()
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
