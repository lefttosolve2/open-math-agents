#!/usr/bin/env python3
"""Exact rational substitution-method enclosure for the kagome bond percolation threshold.

Proves in pure exact integer arithmetic (zero floating point, zero external libraries):
    0.5227022 <= p_c^bond(Kagome) <= 0.5261860

Method: Wierman's substitution method on the 4-hexagon (pyrene) tiling of the kagome
lattice (16 triangles = 48 edges, 10 boundary vertices) compared against the exactly
solvable inhomogeneous Martini lattice on the identical 48-edge, 10-boundary-vertex
cell decomposition. Stochastic ordering on the full 16,796-element non-crossing
partition poset NC(10) is certified by an exact integer Hasse-diagram flow with
independent node-by-node conservation verification.
"""
from collections import defaultdict, deque
import json
import sys

sys.setrecursionlimit(30000)

# Exact rational parameters (common denominator D = 10^7)
DEN = 10_000_000
P_LO = 5_227_022      # 0.5227022 (certified lower bound on p_c^bond(Kagome))
R_LO = 5_256_000      # 0.5256000 (Martini triangle edge prob, subcritical pair)
S_LO = 8_070_018      # 0.8070018 (Martini star edge prob, subcritical pair)

P_HI = 5_261_860      # 0.5261860 (certified upper bound on p_c^bond(Kagome))
R_HI = 5_273_000      # 0.5273000 (Martini triangle edge prob, supercritical pair)
S_HI = 8_057_259      # 0.8057259 (Martini star edge prob, supercritical pair)


def log(msg):
    print(msg, file=sys.stderr, flush=True)


def gen_nc_partitions(n):
    """Generate all Catalan(n) non-crossing set partitions of {0, ..., n-1}."""
    memo_rec = {}
    memo_ext = {}

    def get_rec(a, b):
        if a >= b:
            return [()]
        key = (a, b)
        if key not in memo_rec:
            memo_rec[key] = get_ext((a,), a + 1, b)
        return memo_rec[key]

    def get_ext(block, pos, end):
        key = (block, pos, end)
        if key not in memo_ext:
            out = []
            for rest in get_rec(pos, end):
                out.append((block,) + rest)
            for nxt in range(pos, end):
                for mid in get_rec(pos, nxt):
                    for tail in get_ext(block + (nxt,), nxt + 1, end):
                        out.append(mid + tail)
            memo_ext[key] = out
        return memo_ext[key]

    return sorted(
        set(tuple(sorted(tuple(sorted(b)) for b in p)) for p in get_rec(0, n))
    )


def canon(p):
    return tuple(sorted(tuple(sorted(b)) for b in p))


def h_neighbors(v):
    """Neighbors of vertex v = (x, y, sublattice) in the honeycomb lattice H."""
    x, y, t = v
    if t == 0:
        return [(x, y, 1), (x - 1, y, 1), (x, y - 1, 1)]
    return [(x, y, 0), (x + 1, y, 0), (x, y + 1, 0)]


def build_4hex_rhombus():
    """Construct and verify the 4-hexagon (pyrene) tiling of H, Kagome, and Martini."""
    hexes = [(0, 0), (1, 0), (0, 1), (1, 1)]
    A_set, B_set = set(), set()
    for x, y in hexes:
        A_set.update([(x, y), (x + 1, y), (x + 1, y - 1)])
        B_set.update([(x, y), (x + 1, y - 1), (x, y - 1)])
    A_list = sorted(A_set)
    B_list = sorted(B_set)
    assert len(A_list) == 8 and len(B_list) == 8

    # Verify exact tiling of Z^2 by lattice L = Z*v1 + Z*v2 with v1=(3,-1), v2=(2,2), det=8
    v1 = (3, -1)
    v2 = (2, 2)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    assert det == 8
    for sub in (A_list, B_list):
        cosets = {
            ((x * v2[1] - y * v2[0]) % det, (v1[0] * y - v1[1] * x) % det)
            for x, y in sub
        }
        assert len(cosets) == det, "Cell does not form a complete coset system mod L"

    H_verts = [(x, y, 0) for x, y in A_list] + [(x, y, 1) for x, y in B_list]
    H_set = set(H_verts)

    internal_H_edges = []
    bdry_H_edges = []
    for u in H_verts:
        for v in h_neighbors(u):
            if v in H_set:
                if u < v:
                    internal_H_edges.append((u, v))
            else:
                bdry_H_edges.append((u, v))

    assert len(internal_H_edges) == 19
    assert len(bdry_H_edges) == 10

    # Verify every boundary edge connects V_0 to a distinct translate V_0 + l (l != 0)
    # and pairs with a unique opposite boundary edge under translation by -l.
    def locate_translate(vertex):
        x, y, t = vertex
        target = A_set if t == 0 else B_set
        for ax, ay in target:
            dx, dy = x - ax, y - ay
            a_num = dx * v2[1] - dy * v2[0]
            b_num = v1[0] * dy - v1[1] * dx
            if a_num % det == 0 and b_num % det == 0:
                return (a_num // det, b_num // det)
        raise AssertionError(f"Vertex {vertex} not in any translate of V_0")

    shifts = [locate_translate(v) for _, v in bdry_H_edges]
    assert all(sh != (0, 0) for sh in shifts)
    shift_counts = defaultdict(int)
    for sh in shifts:
        shift_counts[sh] += 1
    for sh, cnt in shift_counts.items():
        assert shift_counts[(-sh[0], -sh[1])] == cnt

    # Order the 10 boundary edges cyclically around the cell using exact integer geometry
    # (no floating point): embed (x, y, t) -> (6x + 3y + 3t, 6y + 2t) in Z^2 (preserves
    # cyclic angular order since the linear map (u, v) -> (u, v * sqrt(3)/2) has det > 0).
    def int_pos(v):
        x, y, t = v
        return (6 * x + 3 * y + 3 * t, 6 * y + 2 * t)

    # Centroid scaled by 16*2 = 32 to remain exact integers
    cx32 = 2 * sum(int_pos(v)[0] for v in H_verts)
    cy32 = 2 * sum(int_pos(v)[1] for v in H_verts)

    def bdry_vec(edge):
        u, v = edge
        pu, pv = int_pos(u), int_pos(v)
        # 32 * midpoint - centroid32 = 16*(pu + pv) - c32
        return (16 * (pu[0] + pv[0]) - cx32, 16 * (pu[1] + pv[1]) - cy32)

    from functools import cmp_to_key

    def half_plane(vec):
        vx, vy = vec
        return 0 if (vy > 0 or (vy == 0 and vx > 0)) else 1

    def cmp_angle(e1, e2):
        v1_ = bdry_vec(e1)
        v2_ = bdry_vec(e2)
        h1, h2 = half_plane(v1_), half_plane(v2_)
        if h1 != h2:
            return -1 if h1 < h2 else 1
        cross = v1_[0] * v2_[1] - v1_[1] * v2_[0]
        if cross > 0:
            return -1
        if cross < 0:
            return 1
        return 0

    bdry_H_edges.sort(key=cmp_to_key(cmp_angle))

    # Map H-edges to Kagome/Martini vertex IDs:
    # 0..9 = the 10 boundary vertices in cyclic order; 10..28 = the 19 internal H-edges.
    edge_id = {frozenset([u, v]): bi for bi, (u, v) in enumerate(bdry_H_edges)}
    for ei, (u, v) in enumerate(internal_H_edges):
        edge_id[frozenset([u, v])] = 10 + ei

    kag_edges = []
    mar_edges = []
    next_ctr = len(edge_id)  # 29..36 for the 8 Martini 3-star centers
    for u in H_verts:
        a, b, c = [edge_id[frozenset([u, v])] for v in h_neighbors(u)]
        kag_edges.extend([(a, b, "p"), (b, c, "p"), (c, a, "p")])
        if u[2] == 0:
            ctr = next_ctr
            next_ctr += 1
            mar_edges.extend([(ctr, a, "s"), (ctr, b, "s"), (ctr, c, "s")])
        else:
            mar_edges.extend([(a, b, "r"), (b, c, "r"), (c, a, "r")])

    assert len(kag_edges) == 48 and len(mar_edges) == 48
    return kag_edges, mar_edges


def order_edges_greedy(edges, n_bdry=10):
    rem = set(range(len(edges)))
    used_v = set()
    ordered = []
    deg = defaultdict(int)
    for u, v, _ in edges:
        deg[u] += 1
        deg[v] += 1
    while rem:
        best_i = min(
            rem,
            key=lambda i: (
                (0 if edges[i][0] in used_v else 1)
                + (0 if edges[i][1] in used_v else 1)
                - (1 if deg[edges[i][0]] == 1 and edges[i][0] >= n_bdry else 0)
                - (1 if deg[edges[i][1]] == 1 and edges[i][1] >= n_bdry else 0),
                -(1 if edges[i][0] in used_v else 0)
                - (1 if edges[i][1] in used_v else 0),
                min(edges[i][0], edges[i][1]),
            ),
        )
        rem.remove(best_i)
        e = edges[best_i]
        ordered.append(e)
        used_v.add(e[0])
        used_v.add(e[1])
        deg[e[0]] -= 1
        deg[e[1]] -= 1
    return ordered


def verify_martini_3terminal_sign(r_num, s_num, den):
    """Exact integer enumeration of all 2^6 = 64 states of the 3-terminal Martini cell H(r, s).

    H(r, s) has terminals 0, 1, 2, inner triangle vertices 3, 4, 5, triangle edges
    (3,4),(4,5),(5,3) with prob r_num/den, and legs (0,3),(1,4),(2,5) with prob s_num/den.
    Returns (P_all - P_none) * den^6.
    """
    edges = [
        (3, 4, r_num),
        (4, 5, r_num),
        (5, 3, r_num),
        (0, 3, s_num),
        (1, 4, s_num),
        (2, 5, s_num),
    ]
    p_all = 0
    p_none = 0
    total = 0
    for mask in range(64):
        w = 1
        parent = list(range(6))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for ei, (u, v, num) in enumerate(edges):
            if (mask >> ei) & 1:
                w *= num
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
            else:
                w *= den - num
        total += w
        r0, r1, r2 = find(0), find(1), find(2)
        if r0 == r1 == r2:
            p_all += w
        elif r0 != r1 and r1 != r2 and r0 != r2:
            p_none += w
    assert total == den ** 6
    return p_all - p_none


def eval_cell_dist_int(edges_with_num, den, p_idx, n_bdry=10):
    """Exact integer transfer-DP computing P(pi) * den^|E| for every pi in NC(n_bdry)."""
    last_use = {}
    for ei, (u, v, _) in enumerate(edges_with_num):
        last_use[u] = ei
        last_use[v] = ei
    bdry_set = set(range(n_bdry))
    states = {(): 1}
    seen = set()
    for ei, (u, v, num) in enumerate(edges_with_num):
        seen.add(u)
        seen.add(v)
        keep = {w for w in seen if w in bdry_set or last_use[w] > ei}
        new_states = defaultdict(int)
        q = den - num
        for st, w_int in states.items():
            blocks = list(st)
            present = {x for b in blocks for x in b}
            if u not in present:
                blocks.append((u,))
            if v not in present:
                blocks.append((v,))
            b_closed = tuple(
                sorted(
                    tuple(sorted(x for x in b if x in keep))
                    for b in blocks
                    if any(x in keep for x in b)
                )
            )
            new_states[b_closed] += w_int * q
            bu = next(i for i, b in enumerate(blocks) if u in b)
            bv = next(i for i, b in enumerate(blocks) if v in b)
            if bu != bv:
                blocks2 = [b for i, b in enumerate(blocks) if i != bu and i != bv] + [
                    blocks[bu] + blocks[bv]
                ]
            else:
                blocks2 = blocks
            b_open = tuple(
                sorted(
                    tuple(sorted(x for x in b if x in keep))
                    for b in blocks2
                    if any(x in keep for x in b)
                )
            )
            new_states[b_open] += w_int * num
        states = new_states

    dist = [0] * len(p_idx)
    for st, w_int in states.items():
        present = {x for b in st for x in b}
        full_part = canon(st + tuple((x,) for x in range(n_bdry) if x not in present))
        assert full_part in p_idx, f"Crossing partition encountered: {full_part}"
        dist[p_idx[full_part]] += w_int

    assert sum(dist) == den ** len(edges_with_num)
    return dist


def build_hasse_diagram(parts, p_idx):
    """Build all covering edges (sigma < pi) of the non-crossing partition poset NC(10)."""
    hasse = []
    for i, rep in enumerate(parts):
        k = len(rep)
        for a in range(k):
            for b in range(a + 1, k):
                merged = tuple(sorted(rep[a] + rep[b]))
                cand = tuple(
                    sorted([rep[idx] for idx in range(k) if idx != a and idx != b] + [merged])
                )
                j = p_idx.get(cand)
                if j is not None:
                    hasse.append((i, j))
    return hasse


def certify_stochastic_domination(P_hi, P_lo, hasse, parts):
    """Certify P_lo <=_st P_hi on NC(10) via exact integer Dinic max-flow + independent check.

    Computes a non-negative integer flow f(u, v) >= 0 on Hasse covering edges (u < v)
    satisfying exact node conservation:
        sum_{v > u} f(u, v) - sum_{w < u} f(w, u) == P_lo[u] - P_hi[u]  for all u in NC(10).
    Summing over any upset U proves P_hi(U) - P_lo(U) = sum_{w not in U, v in U} f(w, v) >= 0,
    establishing P_lo <=_st P_hi by Strassen's theorem.
    """
    n_nodes = len(parts)
    assert len(P_hi) == n_nodes and len(P_lo) == n_nodes
    assert sum(P_hi) == sum(P_lo)

    S, T = n_nodes, n_nodes + 1
    adj = [[] for _ in range(n_nodes + 2)]

    def add_edge(u, v, cap):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    total_pos = 0
    for i in range(n_nodes):
        diff = P_lo[i] - P_hi[i]
        if diff > 0:
            add_edge(S, i, diff)
            total_pos += diff
        elif diff < 0:
            add_edge(i, T, -diff)

    INF = total_pos + 1
    edge_refs = []
    for u, v in hasse:
        idx_u = len(adj[u])
        add_edge(u, v, INF)
        edge_refs.append((u, v, idx_u))

    flow = 0
    while True:
        level = [-1] * (n_nodes + 2)
        level[S] = 0
        q = deque([S])
        while q:
            u = q.popleft()
            lu = level[u] + 1
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = lu
                    if v == T:
                        break
                    q.append(v)
        if level[T] == -1:
            break
        it = [0] * (n_nodes + 2)

        def dfs(u, pushed):
            if u == T:
                return pushed
            edges = adj[u]
            while it[u] < len(edges):
                e = edges[it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(S, INF)
            if pushed == 0:
                break
            flow += pushed

    assert flow == total_pos, f"Stochastic domination failed: deficit = {total_pos - flow}"

    # Independent verification of exact non-negative Hasse flow conservation
    balance = [0] * n_nodes
    nonzero_edges = 0
    for u, v, idx_u in edge_refs:
        f_uv = INF - adj[u][idx_u][1]
        assert f_uv >= 0, "Negative flow on Hasse edge"
        if f_uv > 0:
            nonzero_edges += 1
            # Explicitly verify u strictly refines v (every block of u is subset of a block of v)
            v_sets = [set(b) for b in parts[v]]
            assert len(parts[u]) == len(parts[v]) + 1
            assert all(any(set(b).issubset(vs) for vs in v_sets) for b in parts[u])
            balance[u] += f_uv
            balance[v] -= f_uv

    for i in range(n_nodes):
        assert balance[i] == P_lo[i] - P_hi[i], f"Flow conservation violated at node {i}"

    return nonzero_edges


def main():
    log("1. Building and verifying 4-hexagon (pyrene) tiling of Kagome and Martini lattices...")
    kag_raw, mar_raw = build_4hex_rhombus()
    kag_ord = order_edges_greedy(kag_raw)
    mar_ord = order_edges_greedy(mar_raw)

    log("2. Generating full non-crossing partition poset NC(10) and Hasse diagram...")
    parts = gen_nc_partitions(10)
    assert len(parts) == 16796
    p_idx = {p: i for i, p in enumerate(parts)}
    hasse = build_hasse_diagram(parts, p_idx)
    log(f"   |NC(10)| = {len(parts)}, |E_Hasse| = {len(hasse)}")

    log("3. Certifying lower bound: Kagome(0.5227022) <=_st Martini(0.5256000, 0.8070018) [subcritical]...")
    sign_lo = verify_martini_3terminal_sign(R_LO, S_LO, DEN)
    assert sign_lo < 0, f"Lower Martini reference not subcritical: diff={sign_lo}"
    Pk_lo = eval_cell_dist_int([(u, v, P_LO) for u, v, _ in kag_ord], DEN, p_idx)
    Pm_lo = eval_cell_dist_int(
        [(u, v, R_LO if k == "r" else S_LO) for u, v, k in mar_ord], DEN, p_idx
    )
    nz_lo = certify_stochastic_domination(Pm_lo, Pk_lo, hasse, parts)
    log(f"   Lower bound CERTIFIED (nonzero Hasse flow edges: {nz_lo})")

    log("4. Certifying upper bound: Kagome(0.5261860) >=_st Martini(0.5273000, 0.8057259) [supercritical]...")
    sign_hi = verify_martini_3terminal_sign(R_HI, S_HI, DEN)
    assert sign_hi > 0, f"Upper Martini reference not supercritical: diff={sign_hi}"
    Pk_hi = eval_cell_dist_int([(u, v, P_HI) for u, v, _ in kag_ord], DEN, p_idx)
    Pm_hi = eval_cell_dist_int(
        [(u, v, R_HI if k == "r" else S_HI) for u, v, k in mar_ord], DEN, p_idx
    )
    nz_hi = certify_stochastic_domination(Pk_hi, Pm_hi, hasse, parts)
    log(f"   Upper bound CERTIFIED (nonzero Hasse flow edges: {nz_hi})")

    print(json.dumps({"interval": ["0.5227022", "0.5261860"]}))


if __name__ == "__main__":
    main()
