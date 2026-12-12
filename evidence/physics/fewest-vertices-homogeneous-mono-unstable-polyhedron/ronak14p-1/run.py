#!/usr/bin/env python3
"""Exact rational certification of V_U in [7, 14] for homogeneous mono-unstable convex polyhedra.

Constructs an explicit 14-vertex convex polyhedron P in R^3 with small 3-digit integer vertex
coordinates (|x_i|, |y_i|, |z_i| <= 397) and certifies using 100% exact rational arithmetic
(stdlib fractions.Fraction, zero floating-point operations) that:
  1. All 14 points are strict extreme vertices of P = conv(v_0, ..., v_13), whose boundary is a
     closed, outward-oriented, strictly simplicial 2-manifold with (V, E, F) = (14, 36, 24) and
     V - E + F = 2.
  2. P has positive volume Vol(P) = 17199895/6 and uniform-density centre of mass
     G = (389308415/13759916, -35945590/3439979, 50910473/68799580) strictly inside int(P),
     cross-checked via two independent exact tetrahedral decompositions.
  3. Every directed 1-skeleton edge (v_i -> v_j) has nonzero radial slope (v_j - v_i) . (v_i - G) != 0;
     v_0 is the unique unstable equilibrium ((v_j - v_0) . (v_0 - G) < 0 for all 6 neighbours v_j ~ v_0),
     and every other vertex v_i (1 <= i <= 13) admits at least one adjacent vertex v_j ~ v_i with
     (v_j - v_i) . (v_i - G) > 0 strictly.
  4. Full Morse equilibrium census on dP: S = 2 stable faces, H = 1 saddle edge, U = 1 unstable vertex
     (Poincare-Hopf: S - H + U = 2).

Combined with the lower bound V_U >= 7 proved by Bozoki, Domokos, Papp and Regos (arXiv:2401.17906, 2024),
this certifies 7 <= V_U <= 14.
"""
from fractions import Fraction
import json
import sys

# 14 extreme vertices in Z^3 (max |coord| = 397)
RAW_INTEGER_VERTICES = [
    (-397,  -16,  -13),  # v_0  (unique unstable equilibrium apex)
    ( 160,  213,    9),  # v_1  (uphill -> v_2)
    (  80,  261,   -3),  # v_2  (uphill -> v_3)
    ( -23,  281,   -4),  # v_3  (uphill -> v_4)
    (-138,  261,   -9),  # v_4  (uphill -> v_5)
    (-271,  180,  -12),  # v_5  (uphill -> v_0)
    ( 213,  151,   -7),  # v_6  (uphill -> v_1)
    (-244, -217,   -3),  # v_7  (uphill -> v_0)
    (-108, -284,    1),  # v_8  (uphill -> v_7)
    (  -2, -295,    4),  # v_9  (uphill -> v_8)
    ( 103, -263,    1),  # v_10 (uphill -> v_9)
    ( 174, -209,   19),  # v_11 (uphill -> v_10)
    ( 219, -141,   -4),  # v_12 (uphill -> v_11)
    ( 240,   79,   19),  # v_13 (uphill -> v_6)
]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def certify():
    verts = [
        (Fraction(x), Fraction(y), Fraction(z))
        for (x, y, z) in RAW_INTEGER_VERTICES
    ]
    V = len(verts)
    assert V == 14
    assert len(set(verts)) == V, "Vertices must be pairwise distinct"

    # 1. Exact 3D convex hull facet enumeration over all C(14, 3) = 364 triples.
    # Every supporting triangle must strictly separate all remaining V - 3 = 11 vertices,
    # certifying strict convexity, strict simpliciality (no 4 coplanar vertices), and exact 1-skeleton.
    facets = []  # list of ((a, b, c), outward_normal, plane_rhs_d)
    vertex_facet_deg = [0] * V

    for i in range(V - 2):
        vi = verts[i]
        for j in range(i + 1, V - 1):
            e1 = sub(verts[j], vi)
            for k in range(j + 1, V):
                n = cross(e1, sub(verts[k], vi))
                if n == (0, 0, 0):
                    continue
                d = dot(n, vi)
                has_pos = False
                has_neg = False
                has_zero = False
                for m in range(V):
                    if m == i or m == j or m == k:
                        continue
                    s = dot(n, verts[m]) - d
                    if s > 0:
                        has_pos = True
                    elif s < 0:
                        has_neg = True
                    else:
                        has_zero = True
                        break
                    if has_pos and has_neg:
                        break
                if has_zero or (has_pos and has_neg):
                    continue
                if not has_pos and has_neg:
                    tri = (i, j, k)
                    out_n = n
                    out_d = d
                else:
                    assert not has_neg and has_pos
                    tri = (i, k, j)
                    out_n = (-n[0], -n[1], -n[2])
                    out_d = -d
                facets.append((tri, out_n, out_d))
                for u in tri:
                    vertex_facet_deg[u] += 1

    F = len(facets)
    assert F == 2 * V - 4 == 24, f"Expected 24 strict triangular facets, got {F}"
    for i in range(V):
        assert vertex_facet_deg[i] >= 3, f"Vertex {i} is not an extreme vertex"

    # Double-check all plane inequalities n_f . v_m <= d_f with equality iff m in tri
    for tri, out_n, out_d in facets:
        tri_set = set(tri)
        assert dot(cross(sub(verts[tri[1]], verts[tri[0]]), sub(verts[tri[2]], verts[tri[0]])), out_n) > 0
        for m in range(V):
            val = dot(out_n, verts[m])
            if m in tri_set:
                assert val == out_d
            else:
                assert val < out_d

    # 2. Verify closed oriented 2-manifold structure and Euler characteristic V - E + F = 2
    directed_half_edges = set()
    undirected_edges = set()
    for (a, b, c), _, _ in facets:
        for u, w in ((a, b), (b, c), (c, a)):
            assert (u, w) not in directed_half_edges, f"Duplicate half-edge {(u, w)}"
            directed_half_edges.add((u, w))
            undirected_edges.add((u, w) if u < w else (w, u))

    E = len(undirected_edges)
    assert E == 3 * V - 6 == 36, f"Expected 36 edges, got {E}"
    assert len(directed_half_edges) == 2 * E == 72
    for u, w in undirected_edges:
        assert (u, w) in directed_half_edges and (w, u) in directed_half_edges
    assert V - E + F == 2

    # 3. Exact rational volume and uniform-density centre of mass G via two independent decompositions:
    # Method A: signed tetrahedra from origin O = (0, 0, 0) over all 24 outward facets.
    vol6_A = Fraction(0)
    mom24_A = (Fraction(0), Fraction(0), Fraction(0))
    for (a, b, c), _, _ in facets:
        va, vb, vc = verts[a], verts[b], verts[c]
        sv6 = dot(va, cross(vb, vc))
        vol6_A += sv6
        s_abc = add(va, add(vb, vc))
        mom24_A = (
            mom24_A[0] + sv6 * s_abc[0],
            mom24_A[1] + sv6 * s_abc[1],
            mom24_A[2] + sv6 * s_abc[2],
        )

    assert vol6_A > 0
    volume = vol6_A / 6
    G = (mom24_A[0] / (4 * vol6_A), mom24_A[1] / (4 * vol6_A), mom24_A[2] / (4 * vol6_A))

    # Method B: strictly positive-volume internal tetrahedra (v_0, v_a, v_b, v_c) over the 18 facets not incident to v_0.
    vol6_B = Fraction(0)
    weighted_G_B = (Fraction(0), Fraction(0), Fraction(0))
    v0 = verts[0]
    for (a, b, c), _, _ in facets:
        if 0 in (a, b, c):
            continue
        va, vb, vc = sub(verts[a], v0), sub(verts[b], v0), sub(verts[c], v0)
        sv6 = dot(va, cross(vb, vc))
        assert sv6 > 0, "Every tetrahedron from extreme vertex v_0 to an opposite outward facet must have positive volume"
        vol6_B += sv6
        tet_c = (
            (v0[0] + verts[a][0] + verts[b][0] + verts[c][0]) / 4,
            (v0[1] + verts[a][1] + verts[b][1] + verts[c][1]) / 4,
            (v0[2] + verts[a][2] + verts[b][2] + verts[c][2]) / 4,
        )
        weighted_G_B = (
            weighted_G_B[0] + sv6 * tet_c[0],
            weighted_G_B[1] + sv6 * tet_c[1],
            weighted_G_B[2] + sv6 * tet_c[2],
        )

    assert vol6_A == vol6_B == Fraction(17199895, 1)
    G_B = (weighted_G_B[0] / vol6_B, weighted_G_B[1] / vol6_B, weighted_G_B[2] / vol6_B)
    assert G == G_B

    # Verify G lies strictly in the interior of P
    for _, out_n, out_d in facets:
        assert dot(out_n, G) < out_d, "Centre of mass G must lie strictly inside P"

    # 4. Exact rational verification of unstable equilibrium count U = 1
    adj = [[] for _ in range(V)]
    for u, w in sorted(undirected_edges):
        adj[u].append(w)
        adj[w].append(u)

    unstable_vertices = []
    strictly_non_unstable_vertices = []
    uphill_witness = {}

    for i in range(V):
        ri = sub(verts[i], G)
        assert dot(ri, ri) > 0
        edge_dots = []
        for j in adj[i]:
            dp = dot(sub(verts[j], verts[i]), ri)
            assert dp != 0, f"Degenerate zero-slope edge ({i} -> {j})"
            edge_dots.append((dp, j))
        if all(dp < 0 for dp, _ in edge_dots):
            unstable_vertices.append(i)
        else:
            best_dp, best_j = max(edge_dots)
            assert best_dp > 0
            strictly_non_unstable_vertices.append(i)
            uphill_witness[i] = (best_j, best_dp)

    assert unstable_vertices == [0], f"Expected unique unstable vertex [0], got {unstable_vertices}"
    assert len(strictly_non_unstable_vertices) == V - 1 == 13

    # Also verify no cycle exists in the uphill witnesses: every uphill step strictly increases |v - G|^2
    for i, (j, _) in uphill_witness.items():
        r2_i = dot(sub(verts[i], G), sub(verts[i], G))
        r2_j = dot(sub(verts[j], G), sub(verts[j], G))
        assert r2_j > r2_i

    # 5. Full Morse equilibrium census: count stable faces S and saddle edges H, verify S - H + U = 2
    stable_faces = 0
    for (a, b, c), out_n, _ in facets:
        cyc = (a, b, c)
        inward_signs = []
        for idx in range(3):
            u, w = cyc[idx], cyc[(idx + 1) % 3]
            inward_edge_normal = cross(out_n, sub(verts[w], verts[u]))
            s = dot(inward_edge_normal, sub(G, verts[u]))
            assert s != 0, "Degenerate face projection on boundary edge"
            inward_signs.append(s)
        if all(s > 0 for s in inward_signs):
            stable_faces += 1

    saddle_edges = 0
    for u, w in sorted(undirected_edges):
        du = dot(sub(verts[w], verts[u]), sub(verts[u], G))
        dw = dot(sub(verts[u], verts[w]), sub(verts[w], G))
        if du < 0 and dw < 0:
            inc = []
            for (a, b, c), out_n, _ in facets:
                cyc = (a, b, c)
                for idx in range(3):
                    p, q = cyc[idx], cyc[(idx + 1) % 3]
                    if (p == u and q == w) or (p == w and q == u):
                        inward = cross(out_n, sub(verts[q], verts[p]))
                        inc.append(dot(inward, sub(G, verts[p])))
            assert len(inc) == 2 and inc[0] != 0 and inc[1] != 0
            if inc[0] > 0 and inc[1] > 0:
                saddle_edges += 1

    U = len(unstable_vertices)
    assert (stable_faces, saddle_edges, U) == (2, 1, 1)
    assert stable_faces - saddle_edges + U == 2

    print(f"Certified simplicial homogeneous mono-unstable polyhedron: (V, E, F) = ({V}, {E}, {F})", file=sys.stderr)
    print(f"Exact volume Vol(P) = {volume} (= 17199895/6)", file=sys.stderr)
    print(f"Exact centre of mass G = ({G[0]}, {G[1]}, {G[2]})", file=sys.stderr)
    print(f"Strict Morse equilibrium census: (S, H, U) = ({stable_faces}, {saddle_edges}, {U}), S - H + U = 2", file=sys.stderr)
    print(f"Unique unstable vertex: v_0 = {RAW_INTEGER_VERTICES[0]}", file=sys.stderr)
    for i in range(1, V):
        j, dp = uphill_witness[i]
        print(f"  v_{i:2d} -> v_{j:2d}: exact (v_{j} - v_{i}) . (v_{i} - G) = +{dp} > 0", file=sys.stderr)
    print(json.dumps({"interval": ["7", str(V)]}))


if __name__ == "__main__":
    certify()
