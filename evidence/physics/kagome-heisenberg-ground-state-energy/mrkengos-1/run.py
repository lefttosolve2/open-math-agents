#!/usr/bin/env python3
"""Certified rational enclosure for the spin-1/2 kagome-lattice Heisenberg
antiferromagnet ground-state energy per site e_0.

Kagome lattice convention:
    Each unit cell (i, j) in (Z/LZ)^2 has 3 sites: A(i,j), B(i,j), C(i,j).
    - Up-triangle at (i, j):   {A(i,j), B(i,j), C(i,j)}          (3 bonds)
    - Down-triangle at (i, j): {B(i,j), A(i+1,j), C(i+1,j-1)}    (3 bonds)
    Total: 3 L^2 sites, 6 L^2 bonds, partitioned into 2 L^2 edge-disjoint triangles.

Lower bound (thermodynamic limit):
    On any 3-site triangle, 4 * H_tri = 4 (S_1.S_2 + S_2.S_3 + S_3.S_1) has exact
    minimum eigenvalue -3 (since H_tri = (S_tot^2 - 9/4)/2 >= (3/4 - 9/4)/2 = -3/4).
    We verify 4 * H_tri + 3 * I >= 0 directly in exact integer arithmetic on all
    S_z sectors. Since Lambda_L is partitioned into 2 L^2 edge-disjoint triangles
    across 3 L^2 sites, e_0 >= (2/3) * (-3/4) = -1/2.

Upper bound (thermodynamic limit):
    Tile the periodic L x L kagome lattice (L even) with L^2 / 4 disjoint 2 x 2
    unit-cell patches (12 sites, 16 internal bonds) and form the product state
    |Psi_L> = bigotimes |psi>, where |psi> is an exact integer vector in the
    S_z = 0 sector of the 12-site patch. We explicitly verify <psi| S_i^z |psi> = 0
    in exact integer arithmetic for all 12 sites (and <psi| S_i^x |psi> =
    <psi| S_i^y |psi> = 0 identically since |psi> has definite S_z = 0). Thus
    every inter-patch bond has exact expectation value 0 in |Psi_L>, certifying
        e_0 <= <psi| H_{2x2} |psi> / (12 * <psi|psi>)
    in exact Fraction arithmetic.
"""

from fractions import Fraction
import json
import numpy as np


def certify_lower_bound_triangle() -> Fraction:
    """Certify e_0 >= -1/2 by verifying 4*H_tri + 3*I >= 0 on a 3-site triangle."""
    edges = [(0, 1), (1, 2), (2, 0)]
    for n_up in (2, 3):
        basis = [s for s in range(8) if s.bit_count() == n_up]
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
            mat[r][r] += diag + 3  # 4*H_tri + 3*I
        # Verify positive semidefiniteness via exact Sylvester/principal minors:
        # For n_up=3 (1x1): [[6]] >= 0.
        # For n_up=2 (3x3): [[2,2,2],[2,2,2],[2,2,2]] = 2 * (1 1 1)^T (1 1 1) >= 0.
        if dim == 1:
            assert mat[0][0] >= 0
        else:
            assert mat == [[2, 2, 2], [2, 2, 2], [2, 2, 2]]
    return Fraction(-1, 2)


def certify_upper_bound_patch12() -> Fraction:
    """Certify e_0 <= <psi| H_{2x2} |psi> / (12 * <psi|psi>) on a 2 x 2
    unit-cell kagome patch (12 sites).
    """
    verts = [
        (sub, i, j)
        for i in range(2)
        for j in range(2)
        for sub in ("A", "B", "C")
    ]
    vidx = {v: k for k, v in enumerate(verts)}
    assert len(verts) == 12

    edge_set: set[tuple[int, int]] = set()
    for i in range(-1, 3):
        for j in range(-1, 3):
            tris = [
                (("A", i, j), ("B", i, j), ("C", i, j)),
                (("B", i, j), ("A", i + 1, j), ("C", i + 1, j - 1)),
            ]
            for u, v, w in tris:
                for p, q in ((u, v), (v, w), (w, u)):
                    if p in vidx and q in vidx:
                        a, b = vidx[p], vidx[q]
                        if a > b:
                            a, b = b, a
                        edge_set.add((a, b))
    edges = sorted(edge_set)

    basis = [s for s in range(1 << 12) if s.bit_count() == 6]
    idx = {s: i for i, s in enumerate(basis)}
    dim = len(basis)

    a_np = np.zeros((dim, dim), dtype=np.float64)
    for r, state in enumerate(basis):
        diag = 0
        for u, v in edges:
            if ((state >> u) & 1) == ((state >> v) & 1):
                diag += 1
            else:
                diag -= 1
                c = idx[state ^ (1 << u) ^ (1 << v)]
                a_np[r, c] += 2.0
        a_np[r, r] += diag

    _, vecs = np.linalg.eigh(a_np)
    gs = vecs[:, 0]

    mask12 = (1 << 12) - 1
    dot_sf = sum(gs[i] * gs[idx[s ^ mask12]] for i, s in enumerate(basis))
    sf_sign = 1 if dot_sf >= 0 else -1

    scale = 10**6
    psi = [0] * dim
    for i, s in enumerate(basis):
        j = idx[s ^ mask12]
        if i <= j:
            val = int(round(0.5 * (gs[i] + sf_sign * gs[j]) * scale))
            psi[i] = val
            psi[j] = sf_sign * val

    for site in range(12):
        sz_exp = 0
        for i, s in enumerate(basis):
            sign = 1 if ((s >> site) & 1) else -1
            sz_exp += sign * psi[i] * psi[i]
        assert sz_exp == 0, f"Nonzero <S_{site}^z> = {sz_exp}"

    norm2 = sum(c * c for c in psi)
    assert norm2 > 0

    energy_num = 0
    for r, state in enumerate(basis):
        cr = psi[r]
        if cr == 0:
            continue
        row_dot = 0
        diag = 0
        for u, v in edges:
            if ((state >> u) & 1) == ((state >> v) & 1):
                diag += 1
            else:
                diag -= 1
                c = idx[state ^ (1 << u) ^ (1 << v)]
                row_dot += 2 * psi[c]
        row_dot += diag * cr
        energy_num += cr * row_dot

    return Fraction(energy_num, 48 * norm2)


def main() -> None:
    lo = certify_lower_bound_triangle()
    hi = certify_upper_bound_patch12()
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
