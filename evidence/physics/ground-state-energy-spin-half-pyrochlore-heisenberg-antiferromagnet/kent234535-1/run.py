#!/usr/bin/env python3
"""Rigorous exact-rational upper bound on the ground-state energy per site e0
of the spin-1/2 Heisenberg antiferromagnet on the 3D pyrochlore lattice.

Method:
  1. Construct an explicit 432-site periodic supercell of the 3D pyrochlore
     lattice (108 FCC primitive cells, 4 basis sites each) partitioned
     disjointly into 24 congruent 18-site clusters, each formed by 3 adjacent
     6-site hexagons along one of four 1D hexagon chains in a 48-site hard-
     hexagon covering.
  2. Programmatically verify that:
       - every site coordinate lies on the pyrochlore lattice,
       - the 24 clusters cover all 432 / 432 supercell cosets with zero
         overlaps and zero gaps (hence their supercell translates partition
         the infinite 3D pyrochlore lattice bijectively),
       - all 24 clusters have 18 sites and 26 intra-cluster nearest-neighbor
         bonds (squared Euclidean distance 2), and are explicitly graph-
         isomorphic to the canonical cluster C_0.
  3. Find a real trial vector in the Sz_tot = 0, global spin-flip parity
     X^{\otimes 18} = -1 subspace of C_0 via Lanczos, quantize it to exact
     integers in [-10000, 10000], and verify in exact integer arithmetic:
       - nonzero norm,
       - exact Sz_tot = 0 and X^{\otimes 18} |psi_0> = -|psi_0>,
         which guarantees <psi_0 | S_i^a | psi_0> = 0 for all i, a in {x,y,z}
         and therefore exact zero expectation value on every inter-cluster bond,
       - exact rational Rayleigh quotient e_upper = <psi_0 | H_{C_0} | psi_0> /
         (18 <psi_0 | psi_0>) < -0.473118.
  4. Combine with the elementary Anderson lower bound e0 >= -3/4 (each
     tetrahedron has minimum eigenvalue -3/2, and there is 1/2 tetrahedron
     per site) to output a certified closed rational interval containing e0.
"""

from fractions import Fraction
from itertools import combinations
import json
import numpy as np


# FCC primitive lattice vectors (rows) and 4-site pyrochlore basis.
# Nearest-neighbor pairs have squared Euclidean distance d^2 = 2.
FCC_A = np.array([[0, 2, 2], [2, 0, 2], [2, 2, 0]], dtype=np.int64)
PYRO_B = np.array([[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]], dtype=np.int64)

# 48-site base supercell (det = 12) and 432-site periodic supercell (det = 108).
M_BASE = np.array([[1, 0, 2], [0, 2, 0], [0, 0, 6]], dtype=np.int64)
M_BIG = np.array([[1, 0, 2], [0, 6, 0], [0, 0, 18]], dtype=np.int64)


def reduce_fcc(n, m_mat):
    """Reduce integer FCC coordinates n = (x, y, z) modulo Z^3 * m_mat
    for an upper-triangular integer matrix m_mat."""
    d1, d2, d3 = int(m_mat[0, 0]), int(m_mat[1, 1]), int(m_mat[2, 2])
    b, c, e = int(m_mat[0, 1]), int(m_mat[0, 2]), int(m_mat[1, 2])
    x, y, z = int(n[0]), int(n[1]), int(n[2])
    q0 = x // d1
    x -= q0 * d1
    y -= q0 * b
    z -= q0 * c
    q1 = y // d2
    y -= q1 * d2
    z -= q1 * e
    q2 = z // d3
    z -= q2 * d3
    return (x, y, z)


def cart_to_fcc_sub(p):
    """Invert p = n @ FCC_A + PYRO_B[s] and verify p is a valid pyrochlore site."""
    p_mod2 = (p[0] % 2, p[1] % 2, p[2] % 2)
    sub_map = {(0, 0, 0): 0, (0, 1, 1): 1, (1, 0, 1): 2, (1, 1, 0): 3}
    if p_mod2 not in sub_map:
        raise AssertionError(f"Point {p} is not a valid pyrochlore site")
    s = sub_map[p_mod2]
    q0 = p[0] - int(PYRO_B[s, 0])
    q1 = p[1] - int(PYRO_B[s, 1])
    q2 = p[2] - int(PYRO_B[s, 2])
    if (-q0 + q1 + q2) % 4 != 0 or (q0 - q1 + q2) % 4 != 0 or (q0 + q1 - q2) % 4 != 0:
        raise AssertionError(f"Point {p} is not on the FCC+basis lattice")
    n = ((-q0 + q1 + q2) // 4, (q0 - q1 + q2) // 4, (q0 + q1 - q2) // 4)
    rec = n[0] * FCC_A[0] + n[1] * FCC_A[1] + n[2] * FCC_A[2] + PYRO_B[s]
    if tuple(int(v) for v in rec) != p:
        raise AssertionError(f"Reconstruction mismatch for {p}")
    return n, s


def bonds_of_coords(coords):
    """Return sorted list of nearest-neighbor pairs (d^2 == 2) among 3D integer coords."""
    edges = []
    m = len(coords)
    for i in range(m):
        xi, yi, zi = coords[i]
        for j in range(i + 1, m):
            xj, yj, zj = coords[j]
            if (xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2 == 2:
                edges.append((i, j))
    return edges


def find_graph_isomorphism(edges1, edges2, n):
    """Return a bijection mapping[u] = v from graph 1 to graph 2, or None."""
    if len(edges1) != len(edges2):
        return None
    adj1 = [set() for _ in range(n)]
    adj2 = [set() for _ in range(n)]
    for u, v in edges1:
        adj1[u].add(v)
        adj1[v].add(u)
    for u, v in edges2:
        adj2[u].add(v)
        adj2[v].add(u)
    deg1 = [len(a) for a in adj1]
    deg2 = [len(a) for a in adj2]
    order = sorted(range(n), key=lambda u: -deg1[u])
    mapping = [-1] * n
    used = [False] * n

    def backtrack(pos):
        if pos == n:
            return True
        u = order[pos]
        for v in range(n):
            if used[v] or deg2[v] != deg1[u]:
                continue
            ok = True
            for prev_pos in range(pos):
                pu = order[prev_pos]
                pv = mapping[pu]
                if (pu in adj1[u]) != (pv in adj2[v]):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used[v] = True
                if backtrack(pos + 1):
                    return True
                mapping[u] = -1
                used[v] = False
        return False

    if not backtrack(0):
        return None
    # Independently verify the returned bijection preserves all edges.
    mapped_edges = {(min(mapping[u], mapping[v]), max(mapping[u], mapping[v])) for u, v in edges1}
    if mapped_edges != set(edges2):
        raise AssertionError("Graph isomorphism verification failed")
    return mapping


def build_and_verify_tiling():
    """Construct the 48-site hard-hexagon covering and the 432-site tiling by
    24 congruent 18-site triple-hexagon clusters; verify all geometric properties."""
    # Verify coordination number 6 on the infinite pyrochlore lattice.
    nbr_offsets = [[] for _ in range(4)]
    for s1 in range(4):
        for dn0 in (-1, 0, 1):
            for dn1 in (-1, 0, 1):
                for dn2 in (-1, 0, 1):
                    for s2 in range(4):
                        diff = np.array([dn0, dn1, dn2], dtype=np.int64) @ FCC_A + PYRO_B[s2] - PYRO_B[s1]
                        if int(np.dot(diff, diff)) == 2:
                            nbr_offsets[s1].append((dn0, dn1, dn2, s2, (int(diff[0]), int(diff[1]), int(diff[2]))))
        assert len(nbr_offsets[s1]) == 6, f"Expected 6 neighbors for sublattice {s1}"

    # Enumerate all planar 6-edge hexagons in the four {111} planes.
    normals = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    hex_templates = []
    seen = set()
    for s0 in range(4):
        for norm in normals:
            def dfs(cur_n, cur_s, path, visited):
                if len(path) == 6:
                    for dn0, dn1, dn2, s2, diff in nbr_offsets[cur_s]:
                        if diff[0] * norm[0] + diff[1] * norm[1] + diff[2] * norm[2] != 0:
                            continue
                        nxt = ((cur_n[0] + dn0, cur_n[1] + dn1, cur_n[2] + dn2), s2)
                        if nxt == ((0, 0, 0), s0):
                            key = frozenset(path)
                            if key not in seen:
                                seen.add(key)
                                hex_templates.append(list(path))
                    return
                for dn0, dn1, dn2, s2, diff in nbr_offsets[cur_s]:
                    if diff[0] * norm[0] + diff[1] * norm[1] + diff[2] * norm[2] != 0:
                        continue
                    nxt = ((cur_n[0] + dn0, cur_n[1] + dn1, cur_n[2] + dn2), s2)
                    if nxt not in visited:
                        dfs(nxt[0], nxt[1], path + [nxt], visited | {nxt})
            dfs((0, 0, 0), s0, [((0, 0, 0), s0)], {((0, 0, 0), s0)})

    # Build 48-site base supercell and find its 8-hexagon exact cover.
    d1, d2, d3 = int(M_BASE[0, 0]), int(M_BASE[1, 1]), int(M_BASE[2, 2])
    site_idx = {}
    idx = 0
    for x in range(d1):
        for y in range(d2):
            for z in range(d3):
                for s in range(4):
                    site_idx[(x, y, z, s)] = idx
                    idx += 1
    n_base = idx
    assert n_base == 48

    hexes_raw = {}
    for x in range(d1):
        for y in range(d2):
            for z in range(d3):
                for tmpl in hex_templates:
                    verts = []
                    coords = []
                    for dn, s in tmpl:
                        rn = reduce_fcc((x + dn[0], y + dn[1], z + dn[2]), M_BASE)
                        verts.append(site_idx[(rn[0], rn[1], rn[2], s)])
                        p = np.array([x + dn[0], y + dn[1], z + dn[2]], dtype=np.int64) @ FCC_A + PYRO_B[s]
                        coords.append((int(p[0]), int(p[1]), int(p[2])))
                    if len(set(verts)) == 6:
                        fs = frozenset(verts)
                        if fs not in hexes_raw:
                            hexes_raw[fs] = coords

    hex_list = list(hexes_raw.keys())
    site_to_hex = [[] for _ in range(n_base)]
    for hi, h in enumerate(hex_list):
        for v in h:
            site_to_hex[v].append(hi)

    covered = [False] * n_base
    chosen = []

    def exact_cover(rem):
        if rem == 0:
            return True
        best_opts = None
        for v in range(n_base):
            if covered[v]:
                continue
            opts = [hi for hi in site_to_hex[v] if not any(covered[u] for u in hex_list[hi])]
            if not opts:
                return False
            if best_opts is None or len(opts) < len(best_opts):
                best_opts = opts
                if len(best_opts) == 1:
                    break
        for hi in best_opts:
            for u in hex_list[hi]:
                covered[u] = True
            chosen.append(hi)
            if exact_cover(rem - 6):
                return True
            chosen.pop()
            for u in hex_list[hi]:
                covered[u] = False
        return False

    assert exact_cover(n_base), "Failed to find 8-hexagon cover of 48-site base supercell"
    cov_coords = [hexes_raw[hex_list[hi]] for hi in chosen]
    assert len(cov_coords) == 8

    # Construct the 24 disjoint 18-site clusters tiling the 432-site supercell M_BIG.
    l_cart = M_BASE @ FCC_A

    def shift_coords(coords, s_vec):
        sh = np.array(s_vec, dtype=np.int64) @ l_cart
        sx, sy, sz = int(sh[0]), int(sh[1]), int(sh[2])
        return [(x + sx, y + sy, z + sz) for (x, y, z) in coords]

    clusters_24 = []
    # Chains (0, 1) and (2, 3) run along L2 = (0, 1, 0); replicate across t3 in {0, 1, 2}.
    for t3 in range(3):
        clusters_24.append(
            shift_coords(cov_coords[0], (0, 0, t3))
            + shift_coords(cov_coords[1], (0, 0, t3))
            + shift_coords(cov_coords[0], (0, 1, t3))
        )
        clusters_24.append(
            shift_coords(cov_coords[1], (0, 1, t3))
            + shift_coords(cov_coords[0], (0, 2, t3))
            + shift_coords(cov_coords[1], (0, 2, t3))
        )
        clusters_24.append(
            shift_coords(cov_coords[2], (0, 0, t3))
            + shift_coords(cov_coords[3], (-1, 0, t3))
            + shift_coords(cov_coords[2], (0, -1, t3))
        )
        clusters_24.append(
            shift_coords(cov_coords[3], (-1, -1, t3))
            + shift_coords(cov_coords[2], (0, -2, t3))
            + shift_coords(cov_coords[3], (-1, -2, t3))
        )

    # Chains (4, 5) and (6, 7) run along (-2, 0, 1); replicate across t2 in {0, 1, 2}.
    for t2 in range(3):
        clusters_24.append(
            shift_coords(cov_coords[4], (0, t2, 0))
            + shift_coords(cov_coords[5], (0, t2, 0))
            + shift_coords(cov_coords[4], (-2, t2, 1))
        )
        clusters_24.append(
            shift_coords(cov_coords[5], (-2, t2, 1))
            + shift_coords(cov_coords[4], (-4, t2, 2))
            + shift_coords(cov_coords[5], (-4, t2, 2))
        )
        clusters_24.append(
            shift_coords(cov_coords[6], (0, t2, 0))
            + shift_coords(cov_coords[7], (0, t2, 0))
            + shift_coords(cov_coords[6], (-2, t2, 1))
        )
        clusters_24.append(
            shift_coords(cov_coords[7], (-2, t2, 1))
            + shift_coords(cov_coords[6], (-4, t2, 2))
            + shift_coords(cov_coords[7], (-4, t2, 2))
        )

    assert len(clusters_24) == 24

    # Verify exact bijective partition of all 432 cosets of M_BIG.
    seen_cosets = set()
    for ci, cl in enumerate(clusters_24):
        assert len(cl) == 18 and len(set(cl)) == 18, f"Cluster {ci} does not have 18 distinct sites"
        for p in cl:
            n_fcc, sub = cart_to_fcc_sub(p)
            rn = reduce_fcc(n_fcc, M_BIG)
            key = (rn, sub)
            assert key not in seen_cosets, f"Supercell overlap at cluster {ci}, site {key}"
            seen_cosets.add(key)
    assert len(seen_cosets) == 432, f"Expected 432 covered sites, got {len(seen_cosets)}"

    # Verify all 24 clusters are explicitly graph-isomorphic to Cluster 0 (26 edges).
    edges_0 = bonds_of_coords(clusters_24[0])
    assert len(edges_0) == 26, f"Expected 26 internal bonds, got {len(edges_0)}"
    for ci in range(24):
        edges_ci = bonds_of_coords(clusters_24[ci])
        iso = find_graph_isomorphism(edges_0, edges_ci, 18)
        assert iso is not None, f"Cluster {ci} is not graph-isomorphic to Cluster 0"

    return edges_0


def certify_18_site_upper_bound(edges_0):
    """Compute a trial state in the Sz_tot = 0, X^{\otimes 18} = -1 subspace of C_0,
    quantize it to exact integers, and evaluate the exact rational Rayleigh quotient."""
    n = 18
    basis = np.array([sum(1 << i for i in comb) for comb in combinations(range(n), n // 2)], dtype=np.int32)
    basis.sort()
    dim = len(basis)
    assert dim == 48620
    # Verify reversing basis equals global bit-complement (X^{\otimes 18}).
    assert np.all(basis + basis[::-1] == (1 << n) - 1)

    # Build 4 * H_{C_0} in exact integer representation:
    # For each edge (u, v): 4 * (S_u . S_v) = (2 s_u^z)(2 s_v^z) + 2 (S_u^+ S_v^- + S_u^- S_v^+).
    # Diagonal contribution is +1 if spins parallel, -1 if antiparallel; off-diagonal flip is +2.
    diag_4 = np.zeros(dim, dtype=np.int64)
    off_src = []
    off_dst = []
    for u, v in edges_0:
        bu = (basis >> u) & 1
        bv = (basis >> v) & 1
        same = bu == bv
        diag_4 += np.where(same, 1, -1)
        diff_idx = np.nonzero(~same)[0]
        flipped = basis[diff_idx] ^ ((1 << u) | (1 << v))
        dst_idx = np.searchsorted(basis, flipped)
        # Verify exact bit-flip lookup.
        assert np.all(basis[dst_idx] == flipped)
        off_src.append(diff_idx)
        off_dst.append(dst_idx)

    diag_f = 0.25 * diag_4.astype(np.float64)

    def matvec_f(x):
        y = diag_f * x
        for s_idx, d_idx in zip(off_src, off_dst):
            y[d_idx] += 0.5 * x[s_idx]
        return y

    # Deterministic 60-step Lanczos in the X^{\otimes 18} = -1 subspace (untrusted oracle).
    rng = np.random.default_rng(0)
    v0 = rng.standard_normal(dim)
    v0 = v0 - v0[::-1]
    v0 /= np.linalg.norm(v0)

    steps = 60
    v_mat = np.zeros((steps, dim), dtype=np.float64)
    alphas = np.zeros(steps, dtype=np.float64)
    betas = np.zeros(steps - 1, dtype=np.float64)
    v_mat[0] = v0
    w = matvec_f(v_mat[0])
    alphas[0] = float(np.dot(v_mat[0], w))
    w -= alphas[0] * v_mat[0]
    for k in range(1, steps):
        beta = float(np.linalg.norm(w))
        betas[k - 1] = beta
        if beta < 1e-13:
            steps = k
            break
        v_mat[k] = w / beta
        w = matvec_f(v_mat[k]) - beta * v_mat[k - 1]
        alphas[k] = float(np.dot(v_mat[k], w))
        w -= alphas[k] * v_mat[k]
        for j in range(k):
            w -= float(np.dot(v_mat[j], w)) * v_mat[j]

    t_mat = np.diag(alphas[:steps]) + np.diag(betas[: steps - 1], 1) + np.diag(betas[: steps - 1], -1)
    _, evecs = np.linalg.eigh(t_mat)
    psi = evecs[:, 0] @ v_mat[:steps]

    # Quantize to exact integers in [-10000, 10000] with exact -1 spin-flip parity.
    psi = 0.5 * (psi - psi[::-1])
    max_abs = float(np.max(np.abs(psi)))
    assert max_abs > 0.0
    v_int = np.rint(psi * (10000.0 / max_abs)).astype(np.int64)

    # Exact integer verification of symmetry, non-degeneracy, and overflow safety.
    assert int(np.max(np.abs(v_int))) <= 10000
    assert np.all(v_int + v_int[::-1] == 0), "Integer vector failed exact X^{\otimes 18} = -1 parity"

    # Overflow safety: |v_int[i]| <= 10^4 => |v_int[i] * v_int[j]| <= 10^8.
    # For dim = 48620 and |diag_4| <= 26, each int64 sum is <= 26 * 48620 * 10^8 < 1.3e14 << 2^63 - 1.
    norm_sq = int(np.sum(v_int * v_int))
    assert norm_sq > 0

    num_diag = int(np.sum(diag_4 * v_int * v_int))
    num_off = 0
    for s_idx, d_idx in zip(off_src, off_dst):
        num_off += 2 * int(np.sum(v_int[d_idx] * v_int[s_idx]))

    num_4h = num_diag + num_off
    den = 4 * n * norm_sq
    return Fraction(num_4h, den)


def main():
    edges_0 = build_and_verify_tiling()
    upper_bound = certify_18_site_upper_bound(edges_0)
    lower_bound = Fraction(-3, 4)

    assert lower_bound <= upper_bound <= Fraction("-0.473118"), (
        f"Certified bound {upper_bound} ({float(upper_bound):.10f}) did not beat -0.473118"
    )

    print(f"Verified 432-site periodic tiling by 24 isomorphic 18-site clusters (26 bonds each).")
    print(f"Exact rational upper bound: {upper_bound.numerator}/{upper_bound.denominator} "
          f"= {float(upper_bound):.12f}")
    result = {"interval": ["-3/4", f"{upper_bound.numerator}/{upper_bound.denominator}"]}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
