#!/usr/bin/env python3
"""Certified rational enclosure for the ground-state energy per site e_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the triangular lattice.

Lower bound: 14-site compact cluster (4x4 rhombus minus two acute corners) with
exact dyadic two-spin weights summing to H_L under translation + D_6 averaging,
certified via bit-exact int64 Cholesky + Gershgorin residual bounds across all
four (spin-flip Z_2 x spatial-inversion Z_2) blocks of the S^z = 0 sector.

Upper bound: exact rational variational energy of a periodic product of 3x3
(9-site) Cluster Mean-Field states on the triangular lattice.
"""
import json
from fractions import Fraction
from itertools import combinations
import numpy as np

# Exact dyadic denominator D = 2^16 for the 49 inversion-orbit weights on the 14-site cluster.
D = 65536
W_INT = [1804, -1015, 1700, 7377, -572, 397, 1041, 980, 1905, 0, -540, 250, 9, 1224, 1154, 8104, 7983, 1653, -214, -863, 1156, 250, -1442, -1175, -613, -1534, 6415, 1495, -1027, -1653, -1662, -1257, -624, 7167, 964, 62, 1740, -299, 2064, -9, 14885, 1039, 7907, 14696, 4744, 8087, -1290, 15440, -813]

# Exact integer amplitudes of the 9-site (3x3) coplanar Cluster Mean-Field variational state.
PSI9_INT = [0, 1, 0, -3, 0, 4, -1, 1, 0, 3, 0, -9, -1, 17, -7, -10, 1, 0, -3, 26, 2, -47, 7, 63, 3, 26, -23, 0, 19, -15, -19, 29, 0, -15, 10, -41, -1, -73, 22, 24, 0, -110, 71, 40, 8, -224, 65, 12, -3, 421, -103, -534, 7, 391, -61, -139, -111, 510, 9, -250, -94, 336, -33, -47, 0, -4, 1, 17, 0, 0, 1, -5, 1, 1, -7, 10, 1, 5, 0, 18, -2, -47, 19, 15, -7, 0, 4, -52, 7, -63, 19, 29, -4, -52, 25, 0, 1, -3, -19, 126, 1, 95, -40, 15, 8, 82, -79, -90, 0, 166, -58, -19, 19, -551, 127, 533, 4, -472, 78, 105, 94, -172, -69, 63, 85, -92, -3, 11, 0, 15, 0, -110, -1, -3, 8, -82, -10, -41, 71, -40, -19, -126, 79, -90, 3, 421, -111, -510, 19, 551, -94, -172, -103, 534, -9, -250, -127, 533, -69, -63, 0, -226, 71, 417, -7, -314, 65, 125, 71, -417, 0, 408, 79, -502, 104, 81, -23, 0, 9, -138, -19, 210, -33, -45, -9, -138, 70, 0, -69, 20, 8, -4, 1, -73, 8, 224, 1, -95, 0, 166, 22, -24, -65, 12, 40, 15, -58, 19, 7, -391, 94, 336, -4, -472, 85, 92, 61, -139, -33, 47, 78, -105, 3, 11, -7, 314, -79, -502, 0, 299, -58, -90, -65, 125, 104, -81, -58, 90, 0, -15, 19, 210, -69, -20, 25, 0, -3, 3, -33, 45, -8, -4, 3, 3, -1, 0, 1, 0, -15, 248, 4, 201, -73, 94, 15, 248, -226, 0, -3, 788, -314, 93, 0, -1680, 421, 2037, -47, -2302, 391, 861, 421, -2037, 0, 960, 551, -2045, 210, 280, -3, 248, -41, -838, 1, 94, 24, -59, -110, 0, 417, -423, -82, -180, 125, -39, 26, 2037, -534, -1520, 63, 861, -139, -236, -510, 1977, -138, -475, -172, 526, -45, -61, -4, 201, -3, -788, 0, 0, 95, -451, -73, -94, 314, 93, -95, -451, 299, 0, -47, 2302, -551, -2045, 0, 2693, -472, -601, -391, 861, 210, -280, -472, 601, 0, -70, 17, -788, 126, 1668, -5, -451, 15, 222, 224, -180, -502, 150, 166, 0, -90, 17, 15, -2045, 533, 810, -52, -601, 105, 109, 336, -526, -20, 101, 92, -122, 3, 12, 3, 248, -110, 0, 17, 788, -224, -180, -41, 838, -417, -423, -126, 1668, -502, -150, 26, -2037, 510, 1977, -15, -2045, 336, 526, 534, -1520, -138, 475, 533, -810, 20, 101, -9, 0, 40, -423, -10, 93, 12, -39, -40, -423, 408, 0, -90, -150, 81, 5, 0, 960, -250, -475, 29, 280, -47, -61, -250, 475, 0, -100, -63, 101, -4, -11, 1, -94, 82, -180, 5, -451, 166, 0, -24, -59, 125, 39, 15, -222, 90, 17, -63, 861, -172, -526, -52, 601, -92, -122, -139, 236, 45, -61, -105, 109, 3, -12, 10, 93, -90, 150, 18, 0, -19, 17, 12, 39, -81, 5, 19, 17, -15, 0, 29, -280, 63, 101, 0, -70, 11, 12, 47, -61, -4, 11, 11, -12, 0, 1]


def dist2(p, q):
    dx, dy = q[0] - p[0], q[1] - p[1]
    return dx * dx + dx * dy + dy * dy


def verify_lower_bound():
    # 14-site cluster: 4x4 rhombus minus opposite acute corners (0,0) and (3,3)
    sites = [(x, y) for x in range(4) for y in range(4) if (x, y) not in {(0, 0), (3, 3)}]
    n = len(sites)
    assert n == 14
    site_idx = {s: i for i, s in enumerate(sites)}
    perm = [site_idx[(3 - x, 3 - y)] for (x, y) in sites]

    # Build the 49 inversion-orbits of unordered pairs {i, j} in C
    orb_map = {}
    edge_orbs = []
    for i in range(n):
        for j in range(i + 1, n):
            p1 = (min(i, j), max(i, j))
            p2 = (min(perm[i], perm[j]), max(perm[i], perm[j]))
            key = min(p1, p2)
            if key not in orb_map:
                orb_map[key] = len(edge_orbs)
                plist = [p1] if p1 == p2 else [p1, p2]
                edge_orbs.append((dist2(sites[i], sites[j]), plist))
    assert len(edge_orbs) == len(W_INT)

    # 1. Exact verification of the decomposition H_L = (1/12) sum_{x in Lambda_L} sum_{R in D_6} tau_x(R(h))
    # Verify explicitly on an L=9 periodic triangular torus (larger than 2 * diameter(C) = 6).
    L = 9

    def rot60(x, y):
        return (-y, x + y)

    d6 = []
    for refl in (False, True):
        for k in range(6):
            def make_r(r_flag, steps):
                def fn(p):
                    x, y = p
                    if r_flag:
                        x, y = y, x
                    for _ in range(steps):
                        x, y = rot60(x, y)
                    return (x, y)
                return fn
            d6.append(make_r(refl, k))

    torus_w = {}
    for o, (_, plist) in enumerate(edge_orbs):
        wo = Fraction(W_INT[o], 12 * D)
        if wo == 0:
            continue
        for (i, j) in plist:
            pi, pj = sites[i], sites[j]
            for R in d6:
                ri, rj = R(pi), R(pj)
                dx = (rj[0] - ri[0]) % L
                dy = (rj[1] - ri[1]) % L
                canon = min((dx, dy), ((-dx) % L, (-dy) % L))
                torus_w[canon] = torus_w.get(canon, Fraction(0)) + wo

    nn_canon = {
        min((1, 0), (L - 1, 0)),
        min((0, 1), (0, L - 1)),
        min((1, L - 1), (L - 1, 1)),
    }
    for canon, total in torus_w.items():
        if canon in nn_canon:
            assert total == Fraction(1), f"NN bond {canon} has weight {total} != 1"
        else:
            assert total == Fraction(0), f"Non-NN bond {canon} has weight {total} != 0"
    assert all(torus_w.get(c, Fraction(0)) == Fraction(1) for c in nn_canon)

    # 2. Build the 4 symmetry blocks of 4*D*H_tilde in the S^z = 0 sector using exact integer arithmetic.
    states = [sum(1 << b for b in comb) for comb in combinations(range(n), n // 2)]
    full_mask = (1 << n) - 1

    def apply_perm(s):
        out = 0
        for i in range(n):
            if (s >> i) & 1:
                out |= (1 << perm[i])
        return out

    visited = set()
    orbits = []
    for s in states:
        if s in visited:
            continue
        sf = s ^ full_mask
        sp = apply_perm(s)
        sfp = sp ^ full_mask
        for x in (s, sf, sp, sfp):
            visited.add(x)
        orbits.append((s, sf, sp, sfp))

    w_edges = [(i, j, W_INT[o]) for o, (_, plist) in enumerate(edge_orbs) for (i, j) in plist if W_INT[o] != 0]

    # Target shift p0 = -156156 so p0 / (4 * D) = -156156 / 262144 = -0.5956878662109375
    p0 = -156156
    S = 4096  # 2^12: guarantees zero int64 overflow in L_int @ L_int.T

    total_dim = 0
    worst_lb = Fraction(0)
    for cf in (1, -1):
        for cp in (1, -1):
            basis = []
            g_diag = []
            st_to_b = {}
            for (s, sf, sp, sfp) in orbits:
                vec = {}
                for st, c in ((s, 1), (sf, cf), (sp, cp), (sfp, cf * cp)):
                    vec[st] = vec.get(st, 0) + c
                vec = {st: c for st, c in vec.items() if c != 0}
                if not vec:
                    continue
                mag = abs(next(iter(vec.values())))
                assert all(abs(c) == mag for c in vec.values())
                vec = {st: c // mag for st, c in vec.items()}
                bidx = len(basis)
                basis.append(vec)
                g_diag.append(len(vec))  # exact squared norm in {1, 2, 4}
                for st, sgn in vec.items():
                    st_to_b[st] = (bidx, sgn)
            dim = len(basis)
            total_dim += dim

            # Exact integer matrix H4D = 4 * D * H_tilde
            H4D = np.zeros((dim, dim), dtype=np.int64)
            for bidx, vec in enumerate(basis):
                for st, sgn in vec.items():
                    diag_acc = 0
                    for (i, j, wi) in w_edges:
                        mi, mj = 1 << i, 1 << j
                        if ((st & mi) != 0) == ((st & mj) != 0):
                            diag_acc += wi
                        else:
                            diag_acc -= wi
                            st2 = st ^ (mi | mj)
                            if st2 in st_to_b:
                                b2, sgn2 = st_to_b[st2]
                                H4D[bidx, b2] += 2 * wi * sgn * sgn2
                    H4D[bidx, bidx] += diag_acc

            assert np.array_equal(H4D, H4D.T)

            M_int = H4D.copy()
            for a in range(dim):
                M_int[a, a] -= p0 * g_diag[a]

            L_f = np.linalg.cholesky(M_int.astype(np.float64))
            L_int = np.rint(L_f * S).astype(np.int64)

            max_L = int(np.max(np.abs(L_int)))
            max_M = int(np.max(np.abs(M_int)))
            assert max_L * max_L * dim < (1 << 62), "int64 overflow risk in L @ L.T"
            assert max_M * S * S < (1 << 62), "int64 overflow risk in S^2 * M_int"

            # Exact integer residual R_int = S^2 * M_int - L_int @ L_int.T
            R_int = (S * S) * M_int - (L_int @ L_int.T)

            # Exact integer Gershgorin infinity-norm bound
            rho_int = 0
            for a in range(dim):
                row_sum = sum(abs(int(x)) for x in R_int[a])
                if row_sum > rho_int:
                    rho_int = row_sum

            # Since g_a >= 1 for all a, M_int >= -(rho_int / S^2) * I >= -(rho_int / S^2) * G
            sec_lb = Fraction(p0, 4 * D) - Fraction(rho_int, 4 * D * S * S)
            if sec_lb < worst_lb:
                worst_lb = sec_lb

    assert total_dim == 3432  # C(14, 7)
    return worst_lb


def verify_upper_bound():
    # Exact rational variational energy of a periodic product of 3x3 Cluster Mean-Field states
    Lx, Ly = 3, 3
    n = Lx * Ly
    sites = [(x, y) for x in range(Lx) for y in range(Ly)]
    idx = {s: i for i, s in enumerate(sites)}
    dirs = [(1, 0), (0, 1), (1, -1)]
    intra, inter = [], []
    for i, (x, y) in enumerate(sites):
        for dx, dy in dirs:
            nx, ny = x + dx, y + dy
            if (nx, ny) in idx:
                intra.append((i, idx[(nx, ny)]))
            else:
                inter.append((i, idx[(nx % Lx, ny % Ly)]))
    assert len(intra) + len(inter) == 3 * n

    dim = 1 << n
    assert len(PSI9_INT) == dim
    norm2 = sum(c * c for c in PSI9_INT)
    assert norm2 > 0

    e_intra_num = 0
    for i, j in intra:
        mi, mj = 1 << i, 1 << j
        mij = mi | mj
        for s in range(dim):
            c = PSI9_INT[s]
            if c == 0:
                continue
            if ((s & mi) != 0) == ((s & mj) != 0):
                e_intra_num += c * c
            else:
                e_intra_num -= c * c
                e_intra_num += 2 * c * PSI9_INT[s ^ mij]

    sx_num = []
    sz_num = []
    for i in range(n):
        mi = 1 << i
        sx = sum(PSI9_INT[s] * PSI9_INT[s ^ mi] for s in range(dim))
        sz = sum(PSI9_INT[s] * PSI9_INT[s] if (s & mi) else -PSI9_INT[s] * PSI9_INT[s] for s in range(dim))
        sx_num.append(sx)
        sz_num.append(sz)

    e_inter_num = sum(sx_num[i] * sx_num[j] + sz_num[i] * sz_num[j] for i, j in inter)
    ub_exact = (Fraction(e_intra_num, 4 * norm2) + Fraction(e_inter_num, 4 * norm2 * norm2)) / n
    return ub_exact


def main():
    lo = verify_lower_bound()
    hi = verify_upper_bound()
    assert lo < hi
    print(f"Certified lower bound: {float(lo):.10f} ({lo.numerator}/{lo.denominator})")
    print(f"Certified upper bound: {float(hi):.10f} ({hi.numerator}/{hi.denominator})")
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))


if __name__ == "__main__":
    main()
