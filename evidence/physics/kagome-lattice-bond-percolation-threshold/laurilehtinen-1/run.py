"""Certified two-sided enclosure for the kagome-lattice bond percolation threshold.

Method:
  1. Periodic 4-hexagon rhombus tile T_0 of the hexagonal lattice H (16 vertices,
     19 internal edges, B = 10 boundary vertices, index-8 sublattice L = <(-5,-1),(-2,-2)>),
     inducing a 48-edge planar kagome cell with 10 cyclic outer-face boundary vertices.
  2. Comparison against a 1-orbit mirror-anisotropic 3-uniform triangular plane
     hyperlattice T(P) (Bollobas & Riordan, "Percolation on self-dual polygon
     configurations", Bolyai Soc. Math. Stud. 21, 2010, Theorem 1 & Corollary 1,
     arXiv:1001.4674), realized by placing an independent 3-terminal random partition
     (p_3, p_{2,0}, p_{2,1}, p_{2,2}, p_1) at each c=0 vertex of H and independent
     directional bond probabilities (s_0, s_1, s_2) on edges incident to each c=1 vertex.
     By Corollary 1 of Bollobas & Riordan (2010), T(P) exhibits exponential decay
     (theta = 0) whenever P_ABC < P_empty and percolates (theta > 0) whenever P_ABC > P_empty.
  3. Planar exterior-partition 2-terminal cell replacement theorem: checking all
     218,790 distinct-block pairs (S, T) across all 16,795 non-trivial non-crossing
     exterior partitions pi_ext in NC_10 via an exact Bell-bounded coarsening tree
     in 100% arbitrary-precision integer arithmetic (zero floats in verification).

Standard library only (collections, fractions, json, math, sys, time).
"""

from collections import defaultdict
from fractions import Fraction
import json
import math
import sys
import time


# =============================================================================
# 1. Exact rational witnesses
# =============================================================================

# Lower bound witness: proves p_c^bond(K) >= 32743/62500 = 0.523888
LOWER_WITNESS = {
    "p": Fraction(32743, 62500),       # 0.523888
    "s0": Fraction(807887, 1000000),   # 0.807887 (direction 0)
    "s12": Fraction(80799, 100000),    # 0.807990 (directions 1, 2)
    "p3": Fraction(270201, 500000),    # 0.540402
    "p20": Fraction(57739, 500000),    # 0.115478 (pair (1,2) opp dir 0)
    "p212": Fraction(28977, 250000),   # 0.115908 (pairs (2,0) & (0,1))
    "p1": Fraction(7019, 62500),       # 0.112304
}

# Upper bound witness: proves p_c^bond(K) <= 4201/8000 = 0.525125
UPPER_WITNESS = {
    "p": Fraction(4201, 8000),         # 0.525125
    "s0": Fraction(80647, 100000),     # 0.806470 (direction 0)
    "s12": Fraction(808227, 1000000),  # 0.808227 (directions 1, 2)
    "p3": Fraction(543701, 1000000),   # 0.543701
    "p20": Fraction(28421, 250000),    # 0.113684 (pair (1,2) opp dir 0)
    "p212": Fraction(56851, 500000),   # 0.113702 (pairs (2,0) & (0,1))
    "p1": Fraction(115211, 1000000),   # 0.115211
}


# =============================================================================
# 2. Hexagonal lattice H, 4-hexagon rhombus tile, and exact geometry checks
# =============================================================================

def hex_neighbors(x, y, c):
    """Neighbors of vertex (x, y, c) in H, indexed by direction d in {0, 1, 2}.

    Every edge of H joins (x, y, 0) to one of:
      d = 0: (x, y, 1)
      d = 1: (x - 1, y, 1)
      d = 2: (x, y - 1, 1)
    and symmetrically (x, y, 1) to (x, y, 0), (x + 1, y, 0), (x, y + 1, 0).
    """
    if c == 0:
        return [(x, y, 1), (x - 1, y, 1), (x, y - 1, 1)]
    return [(x, y, 0), (x + 1, y, 0), (x, y + 1, 0)]


def hex_pos_int(x, y, c):
    """Exact integer planar coordinates of H under positive-det affine transform.

    True equilateral embedding is (x + y/2 + c/2, (sqrt(3)/2)*(y + c/3)).
    Multiplying x-coord by 6 and y-coord by 6/sqrt(3) gives exact integer coords
    (6x + 3y + 3c, 3y + c), preserving all orientations and segment intersections.
    """
    return (6 * x + 3 * y + 3 * c, 3 * y + c)


def orient2d(a, b, c):
    """Exact integer 2D orientation sign of triangle (a, b, c)."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def segments_properly_intersect(p1, p2, p3, p4):
    """Return True if open/closed segments (p1,p2) and (p3,p4) intersect outside shared endpoints."""
    if p1 == p3 or p1 == p4 or p2 == p3 or p2 == p4:
        return False
    o1 = orient2d(p1, p2, p3)
    o2 = orient2d(p1, p2, p4)
    o3 = orient2d(p3, p4, p1)
    o4 = orient2d(p3, p4, p2)
    if (o1 > 0 and o2 < 0 or o1 < 0 and o2 > 0) and (o3 > 0 and o4 < 0 or o3 < 0 and o4 > 0):
        return True
    # Collinear overlap check
    def on_seg(a, b, q):
        return (min(a[0], b[0]) <= q[0] <= max(a[0], b[0])
                and min(a[1], b[1]) <= q[1] <= max(a[1], b[1]))
    if o1 == 0 and on_seg(p1, p2, p3):
        return True
    if o2 == 0 and on_seg(p1, p2, p4):
        return True
    if o3 == 0 and on_seg(p3, p4, p1):
        return True
    if o4 == 0 and on_seg(p3, p4, p2):
        return True
    return False


def make_4hex_rhombus():
    """Return the 16-vertex 4-hexagon rhombus tile T_0 of H."""
    h0 = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, -1, 1), (1, -1, 0), (0, -1, 1)]
    verts = set()
    for dx, dy in ((0, 0), (1, 0), (0, 1), (1, 1)):
        for (x, y, c) in h0:
            verts.add((x + dx, y + dy, c))
    return sorted(verts)


def verify_and_build_4hex_cells():
    """Verify periodic tiling, bipartiteness, planarity, and outer-face cyclic order,
    then construct the exact Kagome and Bollobas-Riordan hyperlattice cell graphs."""
    tile = make_4hex_rhombus()
    T = set(tile)
    assert len(tile) == 16
    c0_verts = [v for v in tile if v[2] == 0]
    c1_verts = [v for v in tile if v[2] == 1]
    assert len(c0_verts) == 8 and len(c1_verts) == 8

    # 1. Verify connectivity of T_0 in H
    seen = {tile[0]}
    stack = [tile[0]]
    while stack:
        cur = stack.pop()
        for nb in hex_neighbors(*cur):
            if nb in T and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    assert len(seen) == 16, "4-hex tile must be connected"

    # 2. Verify exact periodic tiling of H by L = <v1, v2>, v1=(-5,-1), v2=(-2,-2), det=8
    v1 = (-5, -1)
    v2 = (-2, -2)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    assert det == 8

    # Exact linear coset map mod L: solve (x, y) = (a*v1 + b*v2) via inverse matrix:
    # det * a = v2[1]*x - v2[0]*y = -2x + 2y
    # det * b = -v1[1]*x + v1[0]*y = x - 5y
    # Two points (x,y) and (x',y') are congruent mod L iff (-2(x-x')+2(y-y'))%8==0 and ((x-x')-5(y-y'))%8==0
    # and the quotient residue pair (r1, r2) = ((-2x+2y)%8, (x-5y)%8) uniquely identifies Z^2 / L!
    def coset_key(x, y):
        return ((-2 * x + 2 * y) % 8, (x - 5 * y) % 8)

    c0_cosets = {coset_key(x, y): (x, y, 0) for (x, y, c) in c0_verts}
    c1_cosets = {coset_key(x, y): (x, y, 1) for (x, y, c) in c1_verts}
    assert len(c0_cosets) == 8 and len(c1_cosets) == 8, "Tile must cover all 8 cosets for c=0 and c=1"
    # Verify coset_key(v1) == (0,0) and coset_key(v2) == (0,0) and exactly 8 distinct cosets exist in Z^2
    assert coset_key(*v1) == (0, 0) and coset_key(*v2) == (0, 0)
    all_cosets = {coset_key(x, y) for x in range(8) for y in range(8)}
    assert len(all_cosets) == 8
    assert set(c0_cosets.keys()) == all_cosets and set(c1_cosets.keys()) == all_cosets

    # Verify exact vertex-disjoint tiling and coverage on a finite patch
    covered = {}
    for a in range(-2, 3):
        for b in range(-2, 3):
            dx = a * v1[0] + b * v2[0]
            dy = a * v1[1] + b * v2[1]
            for (x, y, c) in tile:
                pt = (x + dx, y + dy, c)
                assert pt not in covered, f"Tile overlap at {pt}"
                covered[pt] = (a, b)

    # 3. Classify internal and boundary H-edges and verify exact inter-tile gluing
    internal_edges = []
    boundary_edges = []  # (v_in, v_out, direction d)
    for v in tile:
        for d, u in enumerate(hex_neighbors(*v)):
            # Verify symmetric direction indexing between c=0 and c=1
            assert hex_neighbors(*u)[d] == v
            if u in T:
                if v[2] == 0:
                    internal_edges.append((v, u, d))
            else:
                boundary_edges.append((v, u, d))
                # Verify u lies in a distinct neighbor translate with opposite color and same direction d
                assert u in covered and covered[u] != (0, 0)
                assert u[2] == 1 - v[2]
    assert len(internal_edges) == 19
    assert len(boundary_edges) == 10
    assert sum(1 for (vi, _, _) in boundary_edges if vi[2] == 0) == 5
    assert sum(1 for (vi, _, _) in boundary_edges if vi[2] == 1) == 5

    # 4. Verify orientation of cyclic ports (d=0, 1, 2) around EVERY c=0 vertex (all counterclockwise!)
    for v in c0_verts:
        p0, p1, p2 = [hex_pos_int(*u) for u in hex_neighbors(*v)]
        assert orient2d(p0, p1, p2) > 0, "c=0 neighbors (d=0,1,2) must be strictly CCW"

    # 5. Order the 10 boundary H-edges in exact CCW cyclic order around the outer face of T_0
    #    using exact combinatorial planar face traversal (NO floating-point atan2!).
    #    Represent the planar embedded subgraph H_T + boundary stubs:
    #    Each vertex v in T_0 has 3 incident H-edges in strict cyclic CCW order around v:
    #      for c=0: neighbors in order [d=0, d=1, d=2] -> check CCW!
    #      for c=1: neighbors in order [d=0, d=1, d=2] -> check CCW!
    for v in tile:
        pv = hex_pos_int(*v)
        nbs = [hex_pos_int(*u) for u in hex_neighbors(*v)]
        # Verify exact CCW cyclic order of rays pv->nbs[0], pv->nbs[1], pv->nbs[2]
        assert orient2d(pv, nbs[0], nbs[1]) > 0
        assert orient2d(pv, nbs[1], nbs[2]) > 0
        assert orient2d(pv, nbs[2], nbs[0]) > 0

    # Walk the outer face of T_0 (keeping the interior of T_0 on the LEFT of each directed boundary walk,
    # wait: walking CCW around the boundary of T_0 keeps the unbounded exterior face on the RIGHT!):
    # Half-edge (u -> v) where u in T, v in T: next half-edge along the face on the RIGHT of (u -> v)
    # leaves v by taking the NEXT neighbor of v in CCW order after u!
    # Wait: if a boundary stub (v -> out) sticks into the exterior face, walking around the exterior face
    # encounters all 10 stubs in exact cyclic order! Let's traverse the single exterior face of T_0 + stubs
    # (treating each stub as a leaf edge so the walk goes v -> out -> v, recording each stub once!).
    # Start at the bottom-most boundary stub (guaranteed on the outer face!):
    def edge_mid_2x(e):
        p1 = hex_pos_int(*e[0])
        p2 = hex_pos_int(*e[1])
        return (p1[0] + p2[0], p1[1] + p2[1])

    start_stub = min(boundary_edges, key=lambda e: (edge_mid_2x(e)[1], edge_mid_2x(e)[0]))
    # Directed half-edge from start_stub[1] (leaf) -> start_stub[0] (in T) has exterior face on its RIGHT
    # (actually both sides of a leaf stub are the exterior face!).
    # From half-edge (prev -> cur) with cur in T, the next half-edge keeping the face on the RIGHT
    # takes the next neighbor AFTER `prev` in CW order around `cur`!
    # Let's check: around a square (0,0)->(1,0)->(1,1)->(0,1) walked CCW (interior on LEFT, exterior on RIGHT):
    # arriving at (1,0) from (0,0), neighbors of (1,0) in CCW are [(0,0) West? No: East, North, West].
    # From West (0,0), going CW goes to North (1,1) (turning LEFT, keeping exterior on RIGHT!).
    # WAIT: East -> North -> West -> South is CCW. So after West in CW order is North! YES!
    # Let's verify the signed area of the resulting 10-gon of boundary midpoints is strictly POSITIVE (CCW)!
    ordered_boundary = []
    cur_prev, cur = start_stub[1], start_stub[0]
    visited_he = set()
    while (cur_prev, cur) not in visited_he:
        visited_he.add((cur_prev, cur))
        if cur not in T:
            # Just arrived at an exterior leaf stub endpoint `cur` from `cur_prev` in T!
            # Record this boundary edge (cur_prev, cur, d) and turn around!
            d_match = hex_neighbors(*cur_prev).index(cur)
            ordered_boundary.append((cur_prev, cur, d_match))
            cur_prev, cur = cur, cur_prev
        else:
            # `cur` is in T; its 3 neighbors in CCW order are hex_neighbors(*cur) = [n0, n1, n2].
            # Next in CCW order after `cur_prev` turns RIGHT onto the outer face (keeping interior on LEFT -> CCW boundary)!
            nbs = hex_neighbors(*cur)
            idx = nbs.index(cur_prev)
            nxt = nbs[(idx + 1) % 3]
            cur_prev, cur = cur, nxt

    assert len(ordered_boundary) == 10, f"Expected 10 outer-face stubs, got {len(ordered_boundary)}"
    assert set(ordered_boundary) == set(boundary_edges), "All 10 boundary edges must lie on the single outer face"

    # Verify signed polygon area of the 10 boundary midpoints in ordered_boundary is strictly POSITIVE (CCW!)
    mids = [edge_mid_2x(e) for e in ordered_boundary]
    area2 = sum(mids[i][0] * mids[(i + 1) % 10][1] - mids[(i + 1) % 10][0] * mids[i][1] for i in range(10))
    assert area2 > 0, f"Outer face boundary order must be strictly CCW (area2={area2})"

    # 6. Build Kagome cell graph (vertices 0..9 = boundary in CCW order, 10..28 = 19 internal H-edges)
    B = 10
    edge_id = {}
    kag_pos = {}
    for i, (vi, vo, d) in enumerate(ordered_boundary):
        edge_id[frozenset((vi, vo))] = i
        kag_pos[i] = edge_mid_2x((vi, vo, d))
    for j, (v0, v1, d) in enumerate(internal_edges):
        edge_id[frozenset((v0, v1))] = B + j
        kag_pos[B + j] = edge_mid_2x((v0, v1, d))

    kag_edges = []
    for v in tile:
        inc = [edge_id[frozenset((v, u))] for u in hex_neighbors(*v)]
        kag_edges.append((inc[0], inc[1]))
        kag_edges.append((inc[1], inc[2]))
        kag_edges.append((inc[2], inc[0]))
    assert len(kag_edges) == 48

    # Verify Kagome vertex degrees: boundary vertices deg 2, internal vertices deg 4, zero edge crossings!
    kag_deg = defaultdict(int)
    for u, v in kag_edges:
        kag_deg[u] += 1
        kag_deg[v] += 1
    for i in range(B):
        assert kag_deg[i] == 2
    for i in range(B, B + len(internal_edges)):
        assert kag_deg[i] == 4
    for i in range(len(kag_edges)):
        a, b = kag_edges[i]
        for j in range(i + 1, len(kag_edges)):
            c, d = kag_edges[j]
            assert not segments_properly_intersect(kag_pos[a], kag_pos[b], kag_pos[c], kag_pos[d]), \
                "Kagome cell planar embedding must have zero crossings"

    # 7. Build Bollobas-Riordan comparison cell factors:
    #    - 8 'cell3' factors (one per c=0 vertex v in T_0), ports ordered by direction d=(0, 1, 2)
    #    - 24 'edge' factors (3 per c=1 vertex v in T_0), tagged by direction d in {0, 1, 2}
    next_vid = B
    c0_port = {}
    br_factors = []
    for v in c0_verts:
        ports = []
        for d, u in enumerate(hex_neighbors(*v)):
            ek = frozenset((v, u))
            eid = edge_id[ek]
            if eid < B:
                ports.append(eid)
                c0_port[(v, ek)] = eid
            else:
                pid = next_vid
                next_vid += 1
                c0_port[(v, ek)] = pid
                ports.append(pid)
        br_factors.append(("cell3", ports[0], ports[1], ports[2]))

    for v in c1_verts:
        cv = next_vid
        next_vid += 1
        for d, u in enumerate(hex_neighbors(*v)):
            ek = frozenset((v, u))
            eid = edge_id[ek]
            if eid < B:
                br_factors.append(("edge", cv, eid, d))
            else:
                br_factors.append(("edge", cv, c0_port[(u, ek)], d))

    assert sum(1 for f in br_factors if f[0] == "cell3") == 8
    assert sum(1 for f in br_factors if f[0] == "edge") == 24

    # Verify mirror symmetry of T_0 preserving color and swapping dir 1 <-> dir 2, fixing dir 0
    assert {(y + 1, x - 1, c) for (x, y, c) in T} == T

    return B, kag_edges, br_factors


# =============================================================================
# 3. Exact Bollobas-Riordan Corollary 1 hyperedge verification
# =============================================================================

def verify_witness_criticality(label, w, expect_sign):
    """Verify exact probability normalization and Bollobas-Riordan Corollary 1 sign."""
    p = w["p"]
    s0, s12 = w["s0"], w["s12"]
    p3, p20, p212, p1 = w["p3"], w["p20"], w["p212"], w["p1"]

    assert 0 < p < 1
    assert 0 < s0 < 1 and 0 < s12 < 1
    assert p3 > 0 and p20 > 0 and p212 > 0 and p1 > 0
    assert p3 + p20 + 2 * p212 + p1 == 1

    # Effective 3-uniform hyperedge partition probabilities on T(P) (c=1 vertices A, B, C
    # along directions d=0, 1, 2 respectively):
    s1 = s2 = s12
    p21 = p22 = p212
    P_ABC = s0 * s1 * s2 * p3
    P_AB = s0 * s1 * (1 - s2) * (p3 + p22) + s0 * s1 * s2 * p22
    P_BC = s1 * s2 * (1 - s0) * (p3 + p20) + s0 * s1 * s2 * p20
    P_CA = s2 * s0 * (1 - s1) * (p3 + p21) + s0 * s1 * s2 * p21
    P_empty = (
        (1 - s0) * (1 - s1) * (1 - s2)
        + s0 * (1 - s1) * (1 - s2)
        + (1 - s0) * s1 * (1 - s2)
        + (1 - s0) * (1 - s1) * s2
        + s0 * s1 * (1 - s2) * (p1 + p20 + p21)
        + s1 * s2 * (1 - s0) * (p1 + p21 + p22)
        + s2 * s0 * (1 - s1) * (p1 + p22 + p20)
        + s0 * s1 * s2 * p1
    )
    assert P_ABC > 0 and P_AB > 0 and P_BC > 0 and P_CA > 0 and P_empty > 0
    assert P_ABC + P_AB + P_BC + P_CA + P_empty == 1

    diff = P_ABC - P_empty
    if expect_sign < 0:
        assert diff < 0, f"{label}: expected P_ABC < P_empty, got {diff}"
    else:
        assert diff > 0, f"{label}: expected P_ABC > P_empty, got {diff}"
    print(
        f"[{label}] p={p} ({float(p):.6f}), P_ABC - P_empty = {float(diff):+.6e} "
        f"(exact sign {'< 0 => subcritical' if diff < 0 else '> 0 => supercritical'})",
        file=sys.stderr,
    )


# =============================================================================
# 4. Exact arbitrary-precision integer frontier dynamic programming
# =============================================================================

def canon_part(seq):
    mp = {}
    out = []
    nxt = 0
    for x in seq:
        r = mp.get(x)
        if r is None:
            mp[x] = nxt
            out.append(nxt)
            nxt += 1
        else:
            out.append(r)
    return tuple(out)


def greedy_factor_order(B, factors):
    def fverts(f):
        return (f[1], f[2]) if f[0] == "edge" else (f[1], f[2], f[3])

    rem_deg = defaultdict(int)
    for f in factors:
        for w in fverts(f):
            rem_deg[w] += 1

    rem = list(range(len(factors)))
    ordered = []
    frontier = set()
    while rem:
        best_idx = None
        best_sc = (10**9, 10**9)
        for idx in rem:
            vs = fverts(factors[idx])
            added = sum(1 for w in vs if w not in frontier)
            forgot = sum(1 for w in vs if rem_deg[w] == 1 and w >= B)
            sc = (len(frontier) + added - forgot, added)
            if sc < best_sc:
                best_sc = sc
                best_idx = idx
        rem.remove(best_idx)
        f = factors[best_idx]
        ordered.append(f)
        for w in fverts(f):
            frontier.add(w)
            rem_deg[w] -= 1
            if rem_deg[w] == 0 and w >= B:
                frontier.discard(w)
    return ordered


def exact_kagome_dp(B, kag_edges, p_frac):
    """Compute exact integer boundary partition counts for Kagome cell (denom = p.denominator ** 48)."""
    p_num = p_frac.numerator
    p_den = p_frac.denominator
    q_num = p_den - p_num

    factors = [("edge", u, v) for (u, v) in kag_edges]
    ordered = greedy_factor_order(B, factors)
    last_use = {}
    for step, f in enumerate(ordered):
        last_use[f[1]] = step
        last_use[f[2]] = step

    flist = []
    states = {(): 1}
    for step, f in enumerate(ordered):
        u, v = f[1], f[2]
        new_vs = [w for w in (u, v) if w not in flist]
        if new_vs:
            flist = flist + new_vs
            n_new = len(new_vs)
            ns = {}
            for st, val in states.items():
                mx = max(st) + 1 if st else 0
                ns[st + tuple(range(mx, mx + n_new))] = val
            states = ns

        iu = flist.index(u)
        iv = flist.index(v)
        nxt = defaultdict(int)
        for st, val in states.items():
            nxt[st] += val * q_num
            lu, lv = st[iu], st[iv]
            if lu == lv:
                nxt[st] += val * p_num
            else:
                hi, lo = (lu, lv) if lu > lv else (lv, lu)
                nxt[canon_part(tuple(lo if x == hi else x for x in st))] += val * p_num
        states = nxt

        keep = [i for i, w in enumerate(flist) if w < B or last_use[w] > step]
        if len(keep) < len(flist):
            flist = [flist[i] for i in keep]
            proj = defaultdict(int)
            for st, val in states.items():
                proj[canon_part(tuple(st[i] for i in keep))] += val
            states = proj

    idx_map = [flist.index(b) for b in range(B)]
    out = {}
    for st, val in states.items():
        cst = canon_part(tuple(st[i] for i in idx_map))
        out[cst] = out.get(cst, 0) + val

    total_denom = p_den ** len(kag_edges)
    assert sum(out.values()) == total_denom, "Kagome exact probability mass mismatch"
    return out, total_denom


def exact_br_dp(B, br_factors, w):
    """Compute exact integer boundary partition counts for Bollobas-Riordan comparison cell."""
    s0, s12 = w["s0"], w["s12"]
    s_fracs = [s0, s12, s12]
    p3, p20, p212, p1 = w["p3"], w["p20"], w["p212"], w["p1"]

    # Common denominator for the 5-component 3-terminal cell distribution
    c_den = math.lcm(p3.denominator, p20.denominator, p212.denominator, p1.denominator)
    c_p3 = (p3 * c_den).numerator
    c_p20 = (p20 * c_den).numerator
    c_p212 = (p212 * c_den).numerator
    c_p1 = (p1 * c_den).numerator
    assert c_p3 + c_p20 + 2 * c_p212 + c_p1 == c_den

    s_nums = [sf.numerator for sf in s_fracs]
    s_dens = [sf.denominator for sf in s_fracs]
    s_qnums = [d - n for n, d in zip(s_nums, s_dens)]

    ordered = greedy_factor_order(B, br_factors)
    last_use = {}
    for step, f in enumerate(ordered):
        vs = (f[1], f[2]) if f[0] == "edge" else (f[1], f[2], f[3])
        for v in vs:
            last_use[v] = step

    flist = []
    states = {(): 1}
    total_denom = 1
    for step, f in enumerate(ordered):
        vs = (f[1], f[2]) if f[0] == "edge" else (f[1], f[2], f[3])
        new_vs = [v for v in vs if v not in flist]
        if new_vs:
            flist = flist + new_vs
            n_new = len(new_vs)
            ns = {}
            for st, val in states.items():
                mx = max(st) + 1 if st else 0
                ns[st + tuple(range(mx, mx + n_new))] = val
            states = ns

        nxt = defaultdict(int)
        if f[0] == "edge":
            iu, iv, d = flist.index(f[1]), flist.index(f[2]), f[3]
            pn, qn, dn = s_nums[d], s_qnums[d], s_dens[d]
            total_denom *= dn
            for st, val in states.items():
                nxt[st] += val * qn
                lu, lv = st[iu], st[iv]
                if lu == lv:
                    nxt[st] += val * pn
                else:
                    hi, lo = (lu, lv) if lu > lv else (lv, lu)
                    nxt[canon_part(tuple(lo if x == hi else x for x in st))] += val * pn
        else:
            ia, ib, ic = flist.index(f[1]), flist.index(f[2]), flist.index(f[3])
            total_denom *= c_den
            for st, val in states.items():
                nxt[st] += val * c_p1
                la, lb, lc = st[ia], st[ib], st[ic]
                # pair (1,2) opp dir 0 -> c_p20; pairs (2,0) and (0,1) -> c_p212
                for x1, x2, wt in ((lb, lc, c_p20), (lc, la, c_p212), (la, lb, c_p212)):
                    if x1 == x2:
                        nxt[st] += val * wt
                    else:
                        hi, lo = (x1, x2) if x1 > x2 else (x2, x1)
                        nxt[canon_part(tuple(lo if z == hi else z for z in st))] += val * wt
                if la == lb == lc:
                    nxt[st] += val * c_p3
                else:
                    lo = min(la, lb, lc)
                    nxt[canon_part(tuple(lo if (z == la or z == lb or z == lc) else z for z in st))] += val * c_p3
        states = nxt

        keep = [i for i, v in enumerate(flist) if v < B or last_use[v] > step]
        if len(keep) < len(flist):
            flist = [flist[i] for i in keep]
            proj = defaultdict(int)
            for st, val in states.items():
                proj[canon_part(tuple(st[i] for i in keep))] += val
            states = proj

    idx_map = [flist.index(b) for b in range(B)]
    out = {}
    for st, val in states.items():
        cst = canon_part(tuple(st[i] for i in idx_map))
        out[cst] = out.get(cst, 0) + val

    assert sum(out.values()) == total_denom, "Comparison cell exact probability mass mismatch"
    return out, total_denom


# =============================================================================
# 5. Exact NC_10 generation and Bell-bounded coarsening tree (218,790 events)
# =============================================================================

def gen_noncrossing_partitions(B):
    """Generate all non-crossing partitions of {0, ..., B-1}."""
    sub_memo = {}

    def gen_from(start, end):
        if start == end:
            return [()]
        key = (start, end)
        if key in sub_memo:
            return sub_memo[key]
        ans = []

        def build_blk(blk, prev_end, prefix_parts):
            for tail in gen_from(prev_end, end):
                for pp in prefix_parts:
                    ans.append((blk,) + pp + tail)
            for nxt in range(prev_end, end):
                gap_list = gen_from(prev_end, nxt)
                new_prefix = [pp + gp for pp in prefix_parts for gp in gap_list]
                build_blk(blk + (nxt,), nxt + 1, new_prefix)

        build_blk((start,), start + 1, [()])
        sub_memo[key] = ans
        return ans

    out = []
    for blks in gen_from(0, B):
        p = [0] * B
        for bi, b in enumerate(blks):
            for x in b:
                p[x] = bi
        out.append(canon_part(tuple(p)))
    return out


def build_coarsening_tree(B):
    """Build exact spanning coarsening tree over all non-trivial pi_ext in NC_B (k >= 2 blocks)."""
    nc = gen_noncrossing_partitions(B)
    nc_set = set(nc)
    catalan = math.comb(2 * B, B) // (B + 1)
    assert len(nc) == catalan and len(nc_set) == catalan

    by_k = defaultdict(list)
    for p in nc:
        by_k[max(p) + 1].append(p)

    root = tuple(range(B))
    children = defaultdict(list)
    for k in range(B - 1, 1, -1):
        for p in by_k[k]:
            blks = defaultdict(list)
            for v, b in enumerate(p):
                blks[b].append(v)
            split_b = next(b for b in range(k) if len(blks[b]) >= 2)
            x = blks[split_b][-1]
            p_raw = list(p)
            p_raw[x] = k
            parent = canon_part(tuple(p_raw))
            assert parent in nc_set
            b1 = parent[blks[split_b][0]]
            b2 = parent[x]
            if b1 > b2:
                b1, b2 = b2, b1
            remap = [None] * (k + 1)
            for v in range(B):
                remap[parent[v]] = p[v]
            src = [0] * k
            for ob, nb in enumerate(remap):
                if ob != b2:
                    src[nb] = ob
            children[parent].append((p, b1, b2, tuple(src)))

    return root, children, nc_set


def verify_all_2term_exact_int(B, root, children, diff_int, common_denom, direction):
    """Verify ALL 218,790 2-terminal inequalities in exact arbitrary-precision integers.

    direction == 'lo': asserts sum(diff_int) >= 0 (actually > 0) for every (pi_ext, S < T).
    direction == 'hi': asserts sum(diff_int) <= 0 (actually < 0) for every (pi_ext, S < T).
    """
    min_int = None
    max_int = None
    visited_nodes = 0
    total_pairs = 0

    def dfs(node, k, cur_dist):
        nonlocal min_int, max_int, visited_nodes, total_pairs
        visited_nodes += 1
        n_pairs = k * (k - 1) // 2
        total_pairs += n_pairs
        psums = [0] * n_pairs
        for q, val in cur_dist.items():
            idx = 0
            for i in range(k):
                qi = q[i]
                for j in range(i + 1, k):
                    if qi == q[j]:
                        psums[idx] += val
                    idx += 1
        mn = min(psums)
        mx = max(psums)
        if min_int is None or mn < min_int:
            min_int = mn
        if max_int is None or mx > max_int:
            max_int = mx

        for (child, b1, b2, src) in children.get(node, ()):
            kc = k - 1
            cd = {}
            for q, val in cur_dist.items():
                l1, l2 = q[b1], q[b2]
                if l1 == l2:
                    raw = [q[s] for s in src]
                else:
                    hi, lo = (l1, l2) if l1 > l2 else (l2, l1)
                    raw = [lo if q[s] == hi else q[s] for s in src]
                mp = {}
                out = []
                nxt = 0
                for x in raw:
                    r = mp.get(x)
                    if r is None:
                        mp[x] = nxt
                        out.append(nxt)
                        nxt += 1
                    else:
                        out.append(r)
                cq = tuple(out)
                cd[cq] = cd.get(cq, 0) + val
            dfs(child, kc, cd)

    dfs(root, B, diff_int)

    expected_nodes = (math.comb(2 * B, B) // (B + 1)) - 1
    assert visited_nodes == expected_nodes, f"Visited {visited_nodes} != {expected_nodes}"
    assert total_pairs == 218790, f"Checked {total_pairs} != 218790 pairs"

    if direction == "lo":
        assert min_int > 0, f"Lower bound failed: min_int = {min_int}"
    else:
        assert max_int < 0, f"Upper bound failed: max_int = {max_int}"

    min_f = float(Fraction(min_int, common_denom))
    max_f = float(Fraction(max_int, common_denom))
    print(
        f"[{direction}] Verified ALL {total_pairs} exact integer 2-terminal inequalities "
        f"({visited_nodes} NC_10 nodes): min={min_f:+.6e}, max={max_f:+.6e} -> PASS",
        file=sys.stderr,
    )


def run_side(label, B, kag_edges, br_factors, root, children, nc_set, w):
    t0 = time.time()
    expect_sign = -1 if label == "lo" else +1
    verify_witness_criticality(label, w, expect_sign)

    dk, den_k = exact_kagome_dp(B, kag_edges, w["p"])
    dm, den_m = exact_br_dp(B, br_factors, w)
    t_dp = time.time() - t0

    # Verify 100% of nonzero output states lie in NC_10 (planar consistency check!)
    assert all(p in nc_set for p in dk), "Non-crossing violation in Kagome DP"
    assert all(p in nc_set for p in dm), "Non-crossing violation in comparison DP"

    # Scale to exact integer common denominator (no floats!)
    g = math.gcd(den_k, den_m)
    mult_m = den_k // g
    mult_k = den_m // g
    common_denom = mult_m * den_m
    assert common_denom == mult_k * den_k

    diff_int = {}
    for p in set(dk) | set(dm):
        v = dm.get(p, 0) * mult_m - dk.get(p, 0) * mult_k
        if v != 0:
            diff_int[p] = v
    assert sum(diff_int.values()) == 0, "Difference distribution must sum to zero"

    t1 = time.time()
    verify_all_2term_exact_int(B, root, children, diff_int, common_denom, label)
    t_tree = time.time() - t1
    print(
        f"[{label}] Timing: DP={t_dp:.2f}s, exact int 218,790-event tree={t_tree:.2f}s",
        file=sys.stderr,
    )


def main():
    t_start = time.time()
    B, kag_edges, br_factors = verify_and_build_4hex_cells()
    root, children, nc_set = build_coarsening_tree(B)
    print(
        f"Geometry & NC_10 tree verified in {time.time() - t_start:.2f}s "
        f"(B={B}, |NC_10|={len(nc_set)}, K_edges={len(kag_edges)}, BR_factors={len(br_factors)})",
        file=sys.stderr,
    )

    run_side("lo", B, kag_edges, br_factors, root, children, nc_set, LOWER_WITNESS)
    run_side("hi", B, kag_edges, br_factors, root, children, nc_set, UPPER_WITNESS)

    print(f"Total exact verification time: {time.time() - t_start:.2f}s", file=sys.stderr)
    # Exact decimal representations of 32743/62500 and 4201/8000
    assert Fraction("0.523888") == LOWER_WITNESS["p"]
    assert Fraction("0.525125") == UPPER_WITNESS["p"]
    print(json.dumps({"interval": ["0.523888", "0.525125"]}))


if __name__ == "__main__":
    main()
