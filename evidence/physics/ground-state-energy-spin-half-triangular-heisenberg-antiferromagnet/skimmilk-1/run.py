#!/usr/bin/env python3
"""Exact integer 3x3 FULL-RDM zero-sum dual lower bound and 4-spin rhombus singlet upper bound for the spin-1/2 triangular-lattice Heisenberg antiferromagnet.

Certifies e_0 in [-6138/10000, -7/16] in 100% pure exact arbitrary-precision integer / Fraction arithmetic:
1. Lower bound e_0 >= -6138/10000 (-0.6138):
   - On the 9-site 3x3 cluster C = {0,1,2}^2, the translation-averaged base Hamiltonian h_0 sums over
     all translates on any L x L periodic torus (L >= 3) to H_L identically.
   - 141 exact integer 6-spin symmetrized permutation difference operators
     D_m = (P_pi + P_{pi^-1})_A - (P_pi + P_{pi^-1})_{tau(A)} on the overlapping 2x3 (horizontal)
     and 3x2 (vertical) subclusters telescope identically to 0 under Z^2 translations on every torus,
     and commute with SU(2).
   - Because every SU(2) irreducible spin sector S in {1/2, 3/2, 5/2, 7/2, 9/2} appears in the
     126-dimensional S^z = -1/2 sector, H_C(c) - (-6138/10000) I_512 >= 0 iff its S^z = -1/2 block
     A_int = 240000 * (h_0 + sum_m (c_m / 48000) D_m - (-6138/10000) I_126) is positive definite.
   - Positive definiteness of A_int is certified in 100% exact Python arbitrary-precision integer
     arithmetic via symmetric congruence B_int = Q_int A_int Q_int^T (where Q_int is an integer
     approximate inverse Cholesky factor): verifying B_int[i,i] > sum_{j != i} |B_int[i,j]| for all
     i = 0..125 proves B_int > 0 by Gershgorin's Circle Theorem, hence Q_int is nonsingular and A_int > 0!
2. Upper bound e_0 <= -7/16:
   Disjoint 4-site 5-bond rhombus SU(2)-singlet tiling certifies e_0 <= -7/16.
"""

from fractions import Fraction
from itertools import combinations
import json
import numpy as np

SPECS_3X3 = [(1, (0, 1, 2, 3, 5, 4)), (1, (0, 1, 2, 4, 3, 5)), (0, (0, 1, 2, 4, 5, 3)), (0, (0, 1, 2, 5, 4, 3)), (1, (0, 1, 2, 5, 4, 3)), (0, (0, 1, 3, 2, 4, 5)), (0, (0, 1, 3, 2, 5, 4)), (1, (0, 1, 3, 2, 5, 4)), (0, (0, 1, 4, 5, 2, 3)), (1, (0, 1, 4, 5, 2, 3)), (0, (0, 1, 5, 3, 4, 2)), (1, (0, 1, 5, 3, 4, 2)), (0, (0, 1, 5, 4, 3, 2)), (1, (0, 1, 5, 4, 3, 2)), (0, (0, 2, 1, 3, 4, 5)), (1, (0, 2, 1, 3, 4, 5)), (0, (0, 2, 1, 3, 5, 4)), (1, (0, 2, 1, 3, 5, 4)), (0, (0, 2, 1, 4, 3, 5)), (1, (0, 2, 1, 4, 3, 5)), (0, (0, 2, 1, 5, 4, 3)), (1, (0, 2, 1, 5, 4, 3)), (0, (0, 2, 3, 4, 1, 5)), (1, (0, 3, 2, 1, 4, 5)), (0, (0, 3, 2, 1, 5, 4)), (1, (0, 3, 2, 1, 5, 4)), (0, (0, 3, 4, 1, 2, 5)), (1, (0, 3, 4, 1, 2, 5)), (0, (0, 3, 5, 1, 4, 2)), (1, (0, 3, 5, 1, 4, 2)), (1, (0, 4, 2, 3, 1, 5)), (0, (0, 4, 2, 5, 1, 3)), (1, (0, 4, 2, 5, 1, 3)), (0, (0, 4, 3, 2, 1, 5)), (1, (0, 4, 3, 2, 1, 5)), (1, (0, 4, 5, 3, 1, 2)), (1, (0, 5, 2, 3, 4, 1)), (0, (0, 5, 2, 4, 3, 1)), (1, (0, 5, 2, 4, 3, 1)), (0, (0, 5, 3, 2, 4, 1)), (1, (0, 5, 3, 2, 4, 1)), (0, (0, 5, 4, 3, 2, 1)), (1, (0, 5, 4, 3, 2, 1)), (0, (1, 0, 2, 3, 4, 5)), (1, (1, 0, 2, 3, 4, 5)), (0, (1, 0, 2, 3, 5, 4)), (1, (1, 0, 2, 3, 5, 4)), (0, (1, 0, 2, 4, 3, 5)), (1, (1, 0, 2, 4, 3, 5)), (0, (1, 0, 2, 5, 4, 3)), (1, (1, 0, 2, 5, 4, 3)), (0, (1, 0, 3, 2, 4, 5)), (0, (1, 0, 3, 2, 5, 4)), (1, (1, 0, 3, 2, 5, 4)), (0, (1, 0, 4, 3, 2, 5)), (1, (1, 0, 4, 3, 2, 5)), (0, (1, 0, 4, 5, 2, 3)), (1, (1, 0, 4, 5, 2, 3)), (0, (1, 0, 5, 3, 4, 2)), (1, (1, 0, 5, 3, 4, 2)), (0, (1, 0, 5, 4, 3, 2)), (1, (1, 0, 5, 4, 3, 2)), (0, (2, 1, 0, 3, 4, 5)), (0, (2, 1, 0, 3, 5, 4)), (1, (2, 1, 0, 3, 5, 4)), (0, (2, 1, 0, 4, 3, 5)), (1, (2, 1, 0, 4, 3, 5)), (0, (2, 1, 0, 5, 4, 3)), (1, (2, 1, 0, 5, 4, 3)), (1, (2, 1, 4, 3, 0, 5)), (0, (2, 3, 0, 1, 4, 5)), (1, (2, 3, 0, 1, 4, 5)), (0, (2, 3, 0, 1, 5, 4)), (1, (2, 3, 0, 1, 5, 4)), (0, (2, 4, 0, 3, 1, 5)), (1, (2, 4, 0, 3, 1, 5)), (0, (2, 4, 0, 5, 1, 3)), (1, (2, 4, 0, 5, 1, 3)), (0, (2, 5, 0, 3, 4, 1)), (1, (2, 5, 0, 3, 4, 1)), (0, (2, 5, 0, 4, 3, 1)), (1, (2, 5, 0, 4, 3, 1)), (0, (3, 1, 2, 0, 4, 5)), (1, (3, 1, 2, 0, 4, 5)), (0, (3, 1, 2, 0, 5, 4)), (1, (3, 1, 2, 0, 5, 4)), (0, (3, 1, 4, 0, 2, 5)), (1, (3, 1, 4, 0, 2, 5)), (0, (3, 1, 5, 0, 4, 2)), (1, (3, 1, 5, 0, 4, 2)), (0, (3, 2, 1, 0, 4, 5)), (0, (3, 2, 1, 0, 5, 4)), (1, (3, 2, 1, 0, 5, 4)), (0, (3, 4, 2, 0, 1, 5)), (1, (3, 4, 2, 0, 1, 5)), (0, (3, 4, 5, 0, 1, 2)), (1, (3, 4, 5, 0, 1, 2)), (0, (3, 5, 2, 0, 4, 1)), (1, (3, 5, 2, 0, 4, 1)), (0, (3, 5, 4, 0, 2, 1)), (1, (3, 5, 4, 0, 2, 1)), (0, (4, 1, 2, 3, 0, 5)), (1, (4, 1, 2, 3, 0, 5)), (0, (4, 1, 2, 5, 0, 3)), (1, (4, 1, 2, 5, 0, 3)), (0, (4, 1, 3, 2, 0, 5)), (1, (4, 1, 3, 2, 0, 5)), (0, (4, 1, 5, 3, 0, 2)), (1, (4, 1, 5, 3, 0, 2)), (0, (4, 2, 1, 3, 0, 5)), (1, (4, 2, 1, 3, 0, 5)), (0, (4, 2, 1, 5, 0, 3)), (1, (4, 2, 1, 5, 0, 3)), (0, (4, 3, 2, 1, 0, 5)), (1, (4, 3, 2, 1, 0, 5)), (0, (4, 3, 5, 1, 0, 2)), (1, (4, 3, 5, 1, 0, 2)), (0, (4, 5, 2, 3, 0, 1)), (1, (4, 5, 2, 3, 0, 1)), (0, (4, 5, 3, 2, 0, 1)), (1, (4, 5, 3, 2, 0, 1)), (0, (5, 1, 2, 3, 4, 0)), (1, (5, 1, 2, 3, 4, 0)), (0, (5, 1, 2, 4, 3, 0)), (1, (5, 1, 2, 4, 3, 0)), (0, (5, 1, 3, 2, 4, 0)), (1, (5, 1, 3, 2, 4, 0)), (0, (5, 1, 4, 3, 2, 0)), (1, (5, 1, 4, 3, 2, 0)), (0, (5, 2, 1, 3, 4, 0)), (1, (5, 2, 1, 3, 4, 0)), (0, (5, 2, 1, 4, 3, 0)), (1, (5, 2, 1, 4, 3, 0)), (0, (5, 3, 2, 1, 4, 0)), (1, (5, 3, 2, 1, 4, 0)), (0, (5, 3, 4, 1, 2, 0)), (1, (5, 3, 4, 1, 2, 0)), (0, (5, 4, 2, 3, 1, 0)), (1, (5, 4, 2, 3, 1, 0)), (0, (5, 4, 3, 2, 1, 0)), (1, (5, 4, 3, 2, 1, 0))]

C_DEN = 48000
C_INT = (455, 1964, 1823, -456, 897, -1, 35, 8, -295, -16, 470, -37, -90, -28, -981, -1920, -7, -468, 6, -8, -234, -676, -11, 983, -655, -100, 5, -4, -460, 24, -5, -517, 33, -21, 27, 328, 432, 58, -291, 309, -505, -116, -238, -888, -472, 15, -9, 19, 455, 57, -38, -35, 0, 3, 672, 94, -324, -386, 34, -134, 383, -59, -421, -53, 28, 242, 652, -3, -21, -1813, 285, -5, 324, 371, 504, -38, -5, 0, 195, 47, -7, -327, -451, 22, -33, 119, 462, -56, 6, -6, 102, -373, 61, 5, -306, -6, -6, -123, -205, -55, -4, 48, 463, -217, -62, -326, 515, 130, 207, -22, 289, 0, 321, 115, 238, 66, -10, -18, -4, 9, 6, -5, 6, 372, -214, 7, 2, -201, -377, -356, 197, 5, -7, 211, 351, -1, -3, -4, -7, 2, -5)
UNIT_BONDS = ((1, 0), (0, 1), (1, -1))
LO_NUM, LO_DEN = -6138, 10000
COMMON_D = 240000


def build_sz_basis(n_sites):
    states = [sum(1 << b for b in comb) for comb in combinations(range(n_sites), n_sites // 2)]
    return states, {s: i for i, s in enumerate(states)}


def spin_dot_4_int(states, st_idx, i, j):
    dim = len(states)
    mat = np.zeros((dim, dim), dtype=np.int64)
    for r, s in enumerate(states):
        bi, bj = (s >> i) & 1, (s >> j) & 1
        if bi == bj:
            mat[r, r] = 1
        else:
            mat[r, r] = -1
            mat[r, st_idx[s ^ (1 << i) ^ (1 << j)]] = 2
    return mat


def perm_op_matrix_int(states, st_idx, pi, sub_sites):
    dim = len(states)
    mat = np.zeros((dim, dim), dtype=np.int64)
    for col, s in enumerate(states):
        t = s
        for k in range(6):
            t &= ~(1 << sub_sites[k])
        for k in range(6):
            if (s >> sub_sites[k]) & 1:
                t |= 1 << sub_sites[pi[k]]
        row = st_idx[t]
        mat[row, col] += 1
        mat[col, row] += 1
    return mat


def verify_pd_exact_int_congruence(a_int):
    """Certify a_int > 0 in exact Python arbitrary-precision int arithmetic via Gershgorin on Q A Q^T."""
    n = a_int.shape[0]
    af = a_int.astype(np.float64)
    sc = float(np.max(np.abs(af)))
    chol = np.linalg.cholesky(af / sc)
    linv = np.linalg.inv(chol)
    q_scale = 32768.0 / float(np.max(np.abs(linv)))
    q_py = np.rint(linv * q_scale).astype(np.int64).tolist()
    a_py = a_int.tolist()

    m1 = [[0] * n for _ in range(n)]
    for i in range(n):
        qi = q_py[i]
        m1i = m1[i]
        for k in range(n):
            qik = qi[k]
            if qik:
                ak = a_py[k]
                for j in range(n):
                    m1i[j] += qik * ak[j]

    for i in range(n):
        m1i = m1[i]
        qi = q_py[i]
        diag = sum(m1i[k] * qi[k] for k in range(n))
        if diag <= 0:
            return False
        off_sum = 0
        for j in range(n):
            if j == i:
                continue
            qj = q_py[j]
            off_sum += abs(sum(m1i[k] * qj[k] for k in range(n)))
        if diag <= off_sum:
            return False
    return True


def verify_lower_bound():
    coords = [(x, y) for x in range(3) for y in range(3)]
    c2i = {c: i for i, c in enumerate(coords)}
    states, st_idx = build_sz_basis(9)
    dim = len(states)
    assert dim == 126

    # 48 * h_0 in exact integers
    h0_48 = np.zeros((dim, dim), dtype=np.int64)
    for dx, dy in UNIT_BONDS:
        copies = []
        for x in range(3):
            for y in range(3):
                if (x + dx, y + dy) in c2i:
                    u, v = c2i[(x, y)], c2i[(x + dx, y + dy)]
                    copies.append((min(u, v), max(u, v)))
        assert 12 % len(copies) == 0
        w = 12 // len(copies)
        for u, v in copies:
            h0_48 += w * spin_dot_4_int(states, st_idx, u, v)

    left_2x3 = [c2i[(x, y)] for x in (0, 1) for y in (0, 1, 2)]
    right_2x3 = [c2i[(x, y)] for x in (1, 2) for y in (0, 1, 2)]
    bot_3x2 = [c2i[(x, y)] for x in (0, 1, 2) for y in (0, 1)]
    top_3x2 = [c2i[(x, y)] for x in (0, 1, 2) for y in (1, 2)]

    a_int = (COMMON_D // 48) * h0_48
    scale_c = COMMON_D // C_DEN
    for (mode, pi), ck in zip(SPECS_3X3, C_INT):
        if ck == 0:
            continue
        if mode == 0:
            d_op = perm_op_matrix_int(states, st_idx, pi, left_2x3) - perm_op_matrix_int(states, st_idx, pi, right_2x3)
        else:
            d_op = perm_op_matrix_int(states, st_idx, pi, bot_3x2) - perm_op_matrix_int(states, st_idx, pi, top_3x2)
        a_int += (scale_c * ck) * d_op

    # Subtract (LO_NUM / LO_DEN) * COMMON_D * I_126
    assert COMMON_D % LO_DEN == 0
    a_int -= ((COMMON_D // LO_DEN) * LO_NUM) * np.eye(dim, dtype=np.int64)
    assert verify_pd_exact_int_congruence(a_int), "Exact integer congruence PD certification failed!"
    return Fraction(LO_NUM, LO_DEN)


def spin_dot_matrix(n_sites, i, j):
    dim = 1 << n_sites
    quarter, half = Fraction(1, 4), Fraction(1, 2)
    mat = [[Fraction(0)] * dim for _ in range(dim)]
    for state in range(dim):
        bi, bj = (state >> i) & 1, (state >> j) & 1
        mat[state][state] -= quarter
        swapped = state ^ ((bi ^ bj) << i) ^ ((bi ^ bj) << j)
        mat[state][swapped] += half
    return mat


def verify_upper_bound():
    """Exact rational 4-spin 5-bond rhombus SU(2)-singlet tiling upper bound e_0 <= -7/16."""
    bonds = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3))
    h_rh = [[Fraction(0)] * 16 for _ in range(16)]
    for i, j in bonds:
        sij = spin_dot_matrix(4, i, j)
        for r in range(16):
            for c in range(16):
                h_rh[r][c] += sij[r][c]
    psi = [Fraction(0)] * 16
    for idx, w in ((0b1001, 2), (0b0110, 2), (0b0011, -1), (0b1100, -1), (0b0101, -1), (0b1010, -1)):
        psi[idx] = Fraction(w)
    # Verify exact S_tot = 0 singlet: S_tot^2 |psi> = 0
    s_tot2 = [[Fraction(0)] * 16 for _ in range(16)]
    for r in range(16):
        s_tot2[r][r] = Fraction(3)
    for i in range(4):
        for j in range(i + 1, 4):
            sij = spin_dot_matrix(4, i, j)
            for r in range(16):
                for c in range(16):
                    s_tot2[r][c] += 2 * sij[r][c]
    for r in range(16):
        assert sum(s_tot2[r][c] * psi[c] for c in range(16)) == 0
    nsq = sum(x * x for x in psi)
    eh = sum(psi[r] * h_rh[r][c] * psi[c] for r in range(16) for c in range(16))
    hi = eh / (4 * nsq)
    assert hi == Fraction(-7, 16)
    return hi


def main():
    lo = verify_lower_bound()
    hi = verify_upper_bound()
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))


if __name__ == "__main__":
    main()
