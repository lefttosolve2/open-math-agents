# Modified from Plunkett15 (#249651) and rough93 (#251599), Apache-2.0.
# New work: neighboring-factor extraction, twelve-gate convolution,
# reoptimized rational polygon laws and endpoints. See README.md.
"""Certified two-sided rational enclosure for kagome-lattice-bond-percolation-threshold.

Method:
  1. Periodic 7-hexagon coronene flower cell T_0 of the hexagonal lattice H (24 H-vertices:
     12 black c=0 and 12 white c=1, 30 internal H-edges, B = 12 outer-face boundary midpoints,
     72 independent kagome edges = 24 edge-disjoint kagome triangles), tiling V(H) periodically
     under the index-12 Bravais lattice L = <(6, 0), (2, 2)>.
  2. Self-dual mixed (5-gon + 3-gon) periodic planar polygon configuration (Bollobas & Riordan,
     "Percolation on self-dual polygon configurations", Bolyai Soc. Math. Stud. 21, 2010,
     Theorem 2.1, arXiv:1001.4674): pairs of adjacent black upward triangles meeting at an
     interior (white vertex w, dual hexagon d) contact are fused across explicit disjoint
     1/4-scale Jordan collars inside d into 5-terminal Jordan polygons (|NC_5| = 42 states),
     closed under the orientation-preserving 180-degree half-turn tau_h swapping primal white
     vertices V_P and dual hexagon faces V_D. Every unperturbed polygon law Q_P is strictly
     positive on all states of NC_k and satisfies exact planar Kreweras duality
     Q_{tau_h(P)}(Phi(pi)) = Q_P(pi); shifting rational mass delta = -10^-9 (lower bound) or
     delta = +10^-9 (upper bound) from Empty to Full yields exponential decay (theta = 0) below
     and percolation (theta > 0) above by Theorem 2.1 of Bollobas & Riordan (2010).
  3. Six white boundary-spoke probabilities t_0, ..., t_5 in (0, 1) and strictly positive local
     deconvolved polygon laws L_P inside T_0, verified directly in exact Fraction arithmetic to
     recover P_P upon independent Bernoulli(t_e) boundary-spoke thinning across tile seams.
  4. Verify and average independent gates from the adjacent cell factors.
  5. Exact arbitrary-precision integer frontier dynamic programming over T_0, downward rounding
     onto M = 2^56 with exact integer missing-mass accounting, and exact 64-bit integer
     Zeta-Mobius block-count evaluation across all 3,879,876 non-crossing exterior two-terminal
     events on NC_12 (plus an independent exact Fraction union-find cross-check).

Zero floats are used anywhere in this program, and all checks use `check()` raising RuntimeError
(never `assert`, so `python -O` executes every verification check).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb, factorial, lcm
import sys
import time
import numpy as np


def check(cond, msg="Verification check failed"):
    if not cond:
        raise RuntimeError(msg)


# =============================================================================
# 1. Certified Exact Rational Witnesses (all weights over DEN = 10^11)
# =============================================================================

WITNESSES = {
  "lo": {
    "p": "0.52420438",
    "den": 100000000000,
    "delta": "-1/1000000000",
    "h": 0,
    "orbits": [
      2
    ],
    "t_nums": [
      80760450068,
      80747933805,
      80850843353,
      83362534865,
      80828610719,
      80809350529
    ],
    "sym_nums": {
      "0": [
        9176525672,
        4623780825,
        3442957275,
        3533406863,
        7531088973,
        3805421287,
        1702525073,
        77970,
        7759572,
        30000,
        2062447519,
        30000,
        1935184133,
        4056019355,
        5041872624,
        2233958879,
        1663450373,
        1707157371,
        3931331794,
        3804258734,
        1691272411,
        5556763,
        463026075,
        165303194,
        1906892707,
        30000,
        2072669830,
        4799589417,
        7197133490,
        3879919882,
        21819999,
        25379599,
        9116888,
        2752364,
        28925745,
        227485115,
        237151742,
        4002341831,
        28959487,
        58989,
        4589162018,
        8386168162
      ],
      "1": [
        8386168162,
        4799589417,
        4056019355,
        3931331794,
        7531088973,
        4002341831,
        1906892707,
        28959487,
        58989,
        30000,
        2062447519,
        30000,
        1663450373,
        3442957275,
        4589162018,
        2072669830,
        1935184133,
        1707157371,
        3533406863,
        3879919882,
        1691272411,
        9116888,
        237151742,
        165303194,
        1702525073,
        30000,
        2233958879,
        4623780825,
        7197133490,
        3804258734,
        21819999,
        2752364,
        5556763,
        25379599,
        28925745,
        227485115,
        463026075,
        3805421287,
        77970,
        7759572,
        5041872624,
        9176525672
      ],
      "2": [
        28366180313,
        14416533331,
        14338227839,
        14405874374,
        28473184143
      ],
      "3": [
        28473184143,
        14416533331,
        14338227839,
        14405874374,
        28366180313
      ],
      "4": [
        27117272811,
        12921178217,
        16352848834,
        16491427327,
        27117272811
      ],
      "5": [
        28386283313,
        12578242484,
        15339106047,
        15310084843,
        28386283313
      ],
      "6": [
        28467825887,
        14353122311,
        14431021548,
        14280204367,
        28467825887
      ],
      "7": [
        28472277047,
        14324467718,
        14424568835,
        14323360975,
        28455325425
      ],
      "8": [
        28455325425,
        14324467718,
        14424568835,
        14323360975,
        28472277047
      ],
      "9": [
        29152718385,
        13849556842,
        14034309367,
        13810697021,
        29152718385
      ]
    }
  },
  "hi": {
    "p": "0.52457797",
    "den": 100000000000,
    "delta": "1/1000000000",
    "h": 0,
    "orbits": [
      2
    ],
    "t_nums": [
      80787113134,
      80806136779,
      80712447323,
      82898726308,
      80692561635,
      80753400077
    ],
    "sym_nums": {
      "0": [
        8961624619,
        4921420612,
        3652411698,
        3475882334,
        7616428766,
        3731533354,
        1599936197,
        30000,
        5329211,
        30000,
        2147704722,
        30000,
        2043318573,
        3981886572,
        4847696139,
        2372508112,
        1764114323,
        1831720178,
        3950495643,
        4003756605,
        1624186542,
        30000,
        464006937,
        47437,
        1872554330,
        30000,
        2014065325,
        4888853747,
        7358762769,
        3631574855,
        30000,
        13913098,
        30000,
        58924,
        30000,
        359436827,
        407678,
        3986010861,
        30000,
        58924,
        4217204079,
        8660820009
      ],
      "1": [
        8660820009,
        4888853747,
        3981886572,
        3950495643,
        7616428766,
        3986010861,
        1872554330,
        30000,
        58924,
        30000,
        2147704722,
        30000,
        1764114323,
        3652411698,
        4217204079,
        2014065325,
        2043318573,
        1831720178,
        3475882334,
        3631574855,
        1624186542,
        30000,
        407678,
        47437,
        1599936197,
        30000,
        2372508112,
        4921420612,
        7358762769,
        4003756605,
        30000,
        58924,
        30000,
        13913098,
        30000,
        359436827,
        464006937,
        3731533354,
        30000,
        5329211,
        4847696139,
        8961624619
      ],
      "2": [
        28358517124,
        14240008849,
        14306819102,
        14506344424,
        28588310501
      ],
      "3": [
        28588310501,
        14240008849,
        14306819102,
        14506344424,
        28358517124
      ],
      "4": [
        26901121812,
        13434128405,
        16283475782,
        16480152189,
        26901121812
      ],
      "5": [
        28405279179,
        12916873590,
        15110519771,
        15162048281,
        28405279179
      ],
      "6": [
        28503702081,
        14326101163,
        14257956175,
        14408538500,
        28503702081
      ],
      "7": [
        28447403393,
        14406731210,
        14303490145,
        14385984551,
        28456390701
      ],
      "8": [
        28456390701,
        14406731210,
        14303490145,
        14385984551,
        28447403393
      ],
      "9": [
        28870435640,
        14148658975,
        13939772261,
        14170697484,
        28870435640
      ]
    }
  }
}


def neighbours(v):
    x, y, c = v
    s = 2 * c - 1
    return ((x, y, 1 - c), (x + s, y, 1 - c), (x, y + s, 1 - c))


def key12(x, y):
    return (x - 2 * (y // 2)) % 6 + 6 * (y % 2)


def pos_A(x, y):
    return (
        (6 * x + 3 * y + 3, 3 * y + 1),
        (6 * x + 3 * y - 3, 3 * y + 1),
        (6 * x + 3 * y, 3 * y - 2),
    )


def pos_D(x, y):
    return (
        (6 * x + 3 * y - 3, 3 * y - 1),
        (6 * x + 3 * y + 3, 3 * y - 1),
        (6 * x + 3 * y, 3 * y + 2),
    )


def coset_VP(X, Y):
    check((Y - 1) % 3 == 0, "Invalid V_P Y-coordinate")
    j = (Y - 1) // 3
    check((X - 3 - 3 * j) % 6 == 0, "Invalid V_P X-coordinate")
    i = (X - 3 - 3 * j) // 6
    return key12(i, j), (i, j, 1)


def coset_VD(X, Y):
    check((Y + 1) % 3 == 0, "Invalid V_D Y-coordinate")
    j = (Y + 1) // 3
    check((X - 3 - 3 * j) % 6 == 0, "Invalid V_D X-coordinate")
    i = (X - 3 - 3 * j) // 6
    return key12(i, j), (i, j)


def orient2d(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def segments_properly_intersect(p1, p2, p3, p4):
    """Exact integer segment intersection outside shared endpoints."""
    if p1 == p3 or p1 == p4 or p2 == p3 or p2 == p4:
        return False
    o1 = orient2d(p1, p2, p3)
    o2 = orient2d(p1, p2, p4)
    o3 = orient2d(p3, p4, p1)
    o4 = orient2d(p3, p4, p2)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True

    def on_seg(a, b, q):
        return min(a[0], b[0]) <= q[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= q[1] <= max(a[1], b[1])

    if o1 == 0 and on_seg(p1, p2, p3):
        return True
    if o2 == 0 and on_seg(p1, p2, p4):
        return True
    if o3 == 0 and on_seg(p3, p4, p1):
        return True
    if o4 == 0 and on_seg(p3, p4, p2):
        return True
    return False


def point_strictly_inside_simple_poly(pt, poly):
    """Exact integer winding-number / ray-casting test for pt strictly inside simple CCW polygon poly."""
    # First reject if pt lies on any boundary segment
    m = len(poly)
    for i in range(m):
        a, b = poly[i], poly[(i + 1) % m]
        if orient2d(a, b, pt) == 0:
            if min(a[0], b[0]) <= pt[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= pt[1] <= max(a[1], b[1]):
                return False
    wn = 0
    for i in range(m):
        a, b = poly[i], poly[(i + 1) % m]
        if a[1] <= pt[1]:
            if b[1] > pt[1] and orient2d(a, b, pt) > 0:
                wn += 1
        else:
            if b[1] <= pt[1] and orient2d(a, b, pt) < 0:
                wn -= 1
    return wn != 0


def build_base_coronene():
    """Construct and verify the 24-vertex 7-hexagon coronene periodic cell T_0 and its 12 outer-face terminals."""
    hexagon = ((0, 0, 0), (0, 0, 1), (1, 0, 0), (1, -1, 1), (1, -1, 0), (0, -1, 1))
    centers = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1))
    tile = sorted({(x + i, y + j, c) for x, y, c in hexagon for i, j in centers})
    T_set = set(tile)
    black = [v for v in tile if v[2] == 0]
    white = [v for v in tile if v[2] == 1]
    check(len(black) == 12 and len(white) == 12, "Coronene must have 12 black and 12 white vertices")

    # 1. Verify connectivity of T_0 in H
    seen = {tile[0]}
    stack = [tile[0]]
    while stack:
        cur = stack.pop()
        for nb in neighbours(cur):
            if nb in T_set and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    check(len(seen) == 24, "Coronene tile must be connected")

    # 2. Verify exact periodic tiling under L = <(6, 0), (2, 2)> (det = 12)
    check(key12(6, 0) == 0 and key12(2, 2) == 0, "Generators must lie in kernel of key12")
    all_keys = {key12(x, y) for x in range(12) for y in range(12)}
    check(len(all_keys) == 12, "Quotient Z^2 / L must have size 12")
    check({key12(v[0], v[1]) for v in black} == all_keys, "Black vertices must cover Z^2 / L bijectively")
    check({key12(v[0], v[1]) for v in white} == all_keys, "White vertices must cover Z^2 / L bijectively")

    covered = {}
    for a in range(-2, 3):
        for b in range(-2, 3):
            dx, dy = 6 * a + 2 * b, 2 * b
            for (x, y, c) in tile:
                pt = (x + dx, y + dy, c)
                check(pt not in covered, "Periodic translates of T_0 must be vertex-disjoint")
                covered[pt] = (a, b)

    # 3. Verify cyclic CCW neighbor ordering at every vertex in T_0 and walk the outer face
    def hex_pos(v):
        x, y, c = v
        return (6 * x + 3 * y + 3 * c, 3 * y + c)

    for v in tile:
        pv = hex_pos(v)
        n0, n1, n2 = (hex_pos(u) for u in neighbours(v))
        check(orient2d(pv, n0, n1) > 0 and orient2d(pv, n1, n2) > 0 and orient2d(pv, n2, n0) > 0,
              "Local neighbors must be strictly CCW")

    boundary = {(v, w) for v in tile for w in neighbours(v) if w not in T_set}
    check(len(boundary) == 12, "Coronene must have B = 12 boundary stubs")
    for (v, w) in boundary:
        check(w in covered and covered[w] != (0, 0) and w[2] == 1 - v[2], "Boundary stub must cross to neighbor tile")

    def midpoint_key(edge):
        (x, y, c), (u, v, d) = edge
        return (3 * (y + v) + c + d, 6 * (x + u) + 3 * (y + v + c + d))

    start = min(boundary, key=midpoint_key)
    prev, cur = start[::-1]
    visited, cyclic = set(), []
    while (prev, cur) not in visited:
        visited.add((prev, cur))
        if cur in T_set:
            around = neighbours(cur)
            nxt = around[(around.index(prev) + 1) % 3]
        else:
            cyclic.append((prev, cur))
            nxt = prev
        prev, cur = cur, nxt
    check((prev, cur) == start[::-1] and len(cyclic) == 12 and set(cyclic) == boundary,
          "All 12 boundary stubs must lie on a single outer face")

    mids_2x = [
        (hex_pos(v)[0] + hex_pos(w)[0], hex_pos(v)[1] + hex_pos(w)[1])
        for (v, w) in cyclic
    ]
    area2 = sum(mids_2x[i][0] * mids_2x[(i + 1) % 12][1] - mids_2x[(i + 1) % 12][0] * mids_2x[i][1] for i in range(12))
    check(area2 > 0, "Outer-face boundary ordering must be strictly CCW")

    boundary_id = {edge: i for i, edge in enumerate(cyclic)}
    midpoint_id = {frozenset(edge): i for edge, i in boundary_id.items()}
    kag_pos = {i: mids_2x[i] for i in range(12)}
    for v in black:
        for w in neighbours(v):
            if w in T_set:
                eid = len(midpoint_id)
                midpoint_id[frozenset((v, w))] = eid
                kag_pos[eid] = (hex_pos(v)[0] + hex_pos(w)[0], hex_pos(v)[1] + hex_pos(w)[1])
    check(len(midpoint_id) == 42, "Coronene must have 12 boundary + 30 internal = 42 H-edge midpoints")

    k_tris = [(tuple(midpoint_id[frozenset((v, w))] for w in neighbours(v)), 0) for v in tile]
    k_edges = [(a, b) for (u, v, w), _ in k_tris for a, b in ((u, v), (v, w), (w, u))]
    check(len(k_edges) == 72 and len({frozenset(e) for e in k_edges}) == 72, "Kagome cell must have 72 distinct edges")

    # Verify planar embedding of all 72 Kagome cell edges has zero crossings!
    for i in range(len(k_edges)):
        a, b = k_edges[i]
        for j in range(i + 1, len(k_edges)):
            c, d = k_edges[j]
            check(not segments_properly_intersect(kag_pos[a], kag_pos[b], kag_pos[c], kag_pos[d]),
                  "Kagome cell planar embedding has an edge crossing")

    return tile, T_set, black, white, cyclic, boundary_id, k_tris


def fuse_two_cycles(cyc1, cyc2, w_pt, d_pt):
    L1, L2 = len(cyc1), len(cyc2)
    i1 = next(i for i in range(0, L1, 2) if cyc1[(i - 1) % L1] == d_pt and cyc1[i] == w_pt)
    i2 = next(i for i in range(0, L2, 2) if cyc2[i] == w_pt and cyc2[(i + 1) % L2] == d_pt)
    fused = [cyc1[(i1 + s) % L1] for s in range(L1)] + [cyc2[(i2 + 2 + s) % L2] for s in range(L2 - 2)]
    k = len(fused) // 2
    primals = fused[0::2]
    duals = fused[1::2]
    check(len(set(primals)) == k and len({coset_VP(*p)[0] for p in primals}) == k, "Duplicate primal corner in polygon")
    check(len(set(duals)) == k and len({coset_VD(*d)[0] for d in duals}) == k, "Duplicate dual face in polygon")
    return fused


def noncrossing_partitions(n):
    if n == 0:
        yield ()
        return
    for q in noncrossing_partitions(n - 1):
        exposed = []
        for x in q:
            if x in exposed:
                del exposed[exposed.index(x) + 1 :]
            else:
                exposed.append(x)
        for x in (*exposed, max(q, default=-1) + 1):
            yield q + (x,)


def kreweras_dual_map(cyc_P, cyc_Q, h_val):
    """Verify tau_h congruence of alternating boundary cycles and compute exact Kreweras dual bijection."""
    hx, hy = h_val % 6, h_val // 6
    def tau(pt):
        return (6 * hx + 3 * hy - pt[0], 3 * hy - pt[1])

    k = len(cyc_P) // 2
    p_P, d_P = cyc_P[0::2], cyc_P[1::2]
    q_Q, e_Q = cyc_Q[0::2], cyc_Q[1::2]

    q_cosets = [coset_VP(*q)[0] for q in q_Q]
    d_to_q = []
    shifts = set()
    for d_pt in d_P:
        td = tau(d_pt)
        b = q_cosets.index(coset_VP(*td)[0])
        d_to_q.append(b)
        shifts.add((q_Q[b][0] - td[0], q_Q[b][1] - td[1]))
    check(len(shifts) == 1, "Inconsistent lattice translation across dual polygon")
    lx, ly = next(iter(shifts))
    check(ly % 6 == 0 and (lx - 18 * (ly // 6)) % 36 == 0, "Polygon shift must belong to L")
    for a, p_pt in enumerate(p_P):
        tp = tau(p_pt)
        # In CCW cycle [p_0, d_0, p_1, d_1, ...], d_a sits immediately CCW of p_a, so tau(p_a) + l sits immediately CW of q_{d_to_q[a]}!
        expected_e = e_Q[(d_to_q[a] - 1) % k]
        check((tp[0] + lx, tp[1] + ly) == expected_e, "Alternating primal-dual cycle order mismatch under tau_h")

    states_k = list(noncrossing_partitions(k))
    check(len(states_k) == comb(2 * k, k) // (k + 1), "Catalan count mismatch")
    st_to_idx = {st: idx for idx, st in enumerate(states_k)}
    dual_perm = np.empty(len(states_k), dtype=np.int32)

    for s_idx, pi in enumerate(states_k):
        chords = [(2 * u, 2 * v) for u in range(k) for v in range(u + 1, k) if pi[u] == pi[v]]
        q_labels = list(range(k))
        for a in range(k):
            pa = 2 * a + 1
            for b in range(a + 1, k):
                pb = 2 * b + 1
                if not any((cu < pa < cv) != (cu < pb < cv) for cu, cv in chords):
                    qa, qb = d_to_q[a], d_to_q[b]
                    lo, hi = min(q_labels[qa], q_labels[qb]), max(q_labels[qa], q_labels[qb])
                    q_labels = [lo if z == hi else z for z in q_labels]
        mp = {}
        canon_q = tuple(mp.setdefault(z, len(mp)) for z in q_labels)
        dual_perm[s_idx] = st_to_idx[canon_q]

    check(len(set(dual_perm.tolist())) == len(states_k), "Kreweras dual map must be a bijection")
    empty_idx = st_to_idx[tuple(range(k))]
    full_idx = st_to_idx[(0,) * k]
    check(int(dual_perm[empty_idx]) == full_idx and int(dual_perm[full_idx]) == empty_idx,
          "Kreweras dual map must swap Empty and Full")
    return states_k, st_to_idx, dual_perm


def build_and_verify_fused_polygons(T_set, black, white, cyclic, boundary_id, h_val, chosen_orbit_indices):
    """Build the periodic mixed (5-gon + 3-gon) configuration and verify explicit Jordan-polygon disjointness in Z^2."""
    hx, hy = h_val % 6, h_val // 6
    def tau(pt):
        return (6 * hx + 3 * hy - pt[0], 3 * hy - pt[1])

    tri_cycles = {}
    for idx_b, (x, y, _) in enumerate(black):
        A = pos_A(x, y)
        D = pos_D(x, y)
        tri_cycles[idx_b] = [A[0], D[2], A[1], D[0], A[2], D[1]]

    contacts_in_T0 = []
    for b1 in range(12):
        cyc1 = tri_cycles[b1]
        for b2 in range(12):
            if b1 == b2:
                continue
            cyc2 = tri_cycles[b2]
            for m in range(3):
                d_pt = cyc1[(2 * m - 1) % 6]
                w_pt = cyc1[2 * m]
                if coset_VP(*w_pt)[1] not in T_set:
                    continue
                for n in range(3):
                    if cyc2[2 * n] == w_pt and cyc2[2 * n + 1] == d_pt:
                        contacts_in_T0.append((b1, b2, w_pt, d_pt))

    key_to_b = {key12(v[0], v[1]): i for i, v in enumerate(black)}
    all_orbits = []
    seen_c = set()
    for idx_c, (b1, b2, w_pt, d_pt) in enumerate(contacts_in_T0):
        if idx_c in seen_c:
            continue
        tw, td = tau(w_pt), tau(d_pt)
        tb1 = key_to_b[key12(hx - black[b1][0], hy - black[b1][1])]
        tb2 = key_to_b[key12(hx - black[b2][0], hy - black[b2][1])]
        partner = None
        for idx_p, (pb1, pb2, pw, pd) in enumerate(contacts_in_T0):
            if pb1 == tb2 and pb2 == tb1:
                dx, dy = pw[0] - td[0], pw[1] - td[1]
                if (pd[0] - tw[0], pd[1] - tw[1]) == (dx, dy) and dy % 6 == 0 and (dx - 18 * (dy // 6)) % 36 == 0:
                    partner = idx_p
                    break
        if partner is not None:
            seen_c.add(idx_c)
            seen_c.add(partner)
            all_orbits.append((idx_c, partner))

    white_id = {v: 12 + i for i, v in enumerate(white)}
    white_ports = [(i, v, w) for i, (v, w) in enumerate(cyclic) if v in white_id]
    check(len(white_ports) == 6, "Coronene must have 6 white boundary ports")
    gauge = {(key12(w[0], w[1]), neighbours(v).index(w)): j for j, (_, v, w) in enumerate(white_ports)}

    used_black = set()
    polygons = []
    poly_pairs = []
    jordan_polys_4x = []  # Explicit simple closed CCW polygons in 4x-scaled integer coordinates Z^2!

    def make_poly(cyc, b_list, jordan_4x):
        k = len(cyc) // 2
        primals = cyc[0::2]
        ports, spokes = [], []
        for p_pt in primals:
            _, w_xyz = coset_VP(*p_pt)
            if w_xyz in white_id:
                ports.append(white_id[w_xyz])
                spokes.append(None)
            else:
                hits = [black[b] for b in b_list if w_xyz in neighbours(black[b])]
                check(len(hits) == 1, "Exterior primal corner must belong to unique boundary black triangle")
                vb = hits[0]
                d_dir = neighbours(vb).index(w_xyz)
                ports.append(boundary_id[(vb, w_xyz)])
                spokes.append(gauge[(key12(vb[0], vb[1]), d_dir)])
        pid = len(polygons)
        polygons.append({"cyc": cyc, "k": k, "b_list": b_list, "ports": tuple(ports), "spokes": tuple(spokes)})
        jordan_polys_4x.append(jordan_4x)
        return pid

    def build_5gon_jordan_4x(cyc):
        # cyc[0::2] = [w, p_a, p_b, p_c, p_d], where neck sits in dual downward triangle (w, p_b, p_c)!
        w, pa, pb, pc, pd = [(4 * px, 4 * py) for (px, py) in cyc[0::2]]
        pb_neck = ((3 * w[0] + pb[0]) // 4, (3 * w[1] + pb[1]) // 4)
        pc_neck = ((3 * w[0] + pc[0]) // 4, (3 * w[1] + pc[1]) // 4)
        check(3 * w[0] + pb[0] == 4 * pb_neck[0] and 3 * w[1] + pb[1] == 4 * pb_neck[1], "4x neck coord must be exact int")
        check(3 * w[0] + pc[0] == 4 * pc_neck[0] and 3 * w[1] + pc[1] == 4 * pc_neck[1], "4x neck coord must be exact int")
        return [w, pa, pb, pb_neck, pc_neck, pc, pd]

    for orb_i in chosen_orbit_indices:
        ic, ip = all_orbits[orb_i]
        b1, b2, w1, d1 = contacts_in_T0[ic]
        check(b1 not in used_black and b2 not in used_black, "Black triangles in fusions must be pairwise disjoint")
        cyc_P = fuse_two_cycles(tri_cycles[b1], tri_cycles[b2], w1, d1)
        used_black.update((b1, b2))
        pid1 = make_poly(cyc_P, [b1, b2], build_5gon_jordan_4x(cyc_P))
        if ic == ip:
            _, _, dperm = kreweras_dual_map(cyc_P, cyc_P, h_val)
            check(np.array_equal(dperm[dperm], np.arange(len(dperm))), "Self-dual 5-gon Kreweras map must be an involution")
            poly_pairs.append((pid1, pid1, dperm))
        else:
            pb1, pb2, w2, d2 = contacts_in_T0[ip]
            check(pb1 not in used_black and pb2 not in used_black, "Partner black triangles must be disjoint")
            cyc_Q = fuse_two_cycles(tri_cycles[pb1], tri_cycles[pb2], w2, d2)
            used_black.update((pb1, pb2))
            pid2 = make_poly(cyc_Q, [pb1, pb2], build_5gon_jordan_4x(cyc_Q))
            _, _, dperm = kreweras_dual_map(cyc_P, cyc_Q, h_val)
            poly_pairs.append((pid1, pid2, dperm))

    for b1 in range(12):
        if b1 in used_black:
            continue
        tb1 = key_to_b[key12(hx - black[b1][0], hy - black[b1][1])]
        used_black.add(b1)
        j1 = [(4 * px, 4 * py) for (px, py) in tri_cycles[b1][0::2]]
        pid1 = make_poly(tri_cycles[b1], [b1], j1)
        if tb1 == b1:
            _, _, dperm = kreweras_dual_map(tri_cycles[b1], tri_cycles[b1], h_val)
            check(np.array_equal(dperm[dperm], np.arange(len(dperm))), "Self-dual 3-gon Kreweras map must be an involution")
            poly_pairs.append((pid1, pid1, dperm))
        else:
            check(tb1 not in used_black, "Partner 3-gon already used")
            used_black.add(tb1)
            j2 = [(4 * px, 4 * py) for (px, py) in tri_cycles[tb1][0::2]]
            pid2 = make_poly(tri_cycles[tb1], [tb1], j2)
            _, _, dperm = kreweras_dual_map(tri_cycles[b1], tri_cycles[tb1], h_val)
            poly_pairs.append((pid1, pid2, dperm))

    check(used_black == set(range(12)), "All 12 black triangles per period must be covered")
    all_sp = [s for poly in polygons for s in poly["spokes"] if s is not None]
    check(sorted(all_sp) == list(range(6)), "Each of the 6 boundary spokes must belong to a unique polygon port")

    # Constructive Euclidean Jordan-disk verification across a 3 x 3 superlattice patch in 4x integer coords!
    # Verify: (a) every polygon is a simple CCW Jordan polygon, and (b) all translates have pairwise disjoint interiors!
    patch_polys = []
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            sx, sy = 4 * (36 * a + 18 * b), 4 * (6 * b)
            for jp in jordan_polys_4x:
                sh = [(px + sx, py + sy) for (px, py) in jp]
                m = len(sh)
                area2 = sum(sh[i][0] * sh[(i + 1) % m][1] - sh[(i + 1) % m][0] * sh[i][1] for i in range(m))
                check(area2 > 0, "Jordan polygon must have positive CCW signed area")
                for e1 in range(m):
                    for e2 in range(e1 + 2, m):
                        if e1 == 0 and e2 == m - 1:
                            continue
                        check(not segments_properly_intersect(sh[e1], sh[(e1 + 1) % m], sh[e2], sh[(e2 + 1) % m]),
                              "Jordan polygon self-intersects")
                boxes_x = (min(p[0] for p in sh), max(p[0] for p in sh))
                boxes_y = (min(p[1] for p in sh), max(p[1] for p in sh))
                patch_polys.append((sh, boxes_x, boxes_y))

    for i in range(len(patch_polys)):
        p1, bx1, by1 = patch_polys[i]
        m1 = len(p1)
        c1 = (sum(p[0] for p in p1[:3]) // 3, sum(p[1] for p in p1[:3]) // 3)
        for j in range(i + 1, len(patch_polys)):
            p2, bx2, by2 = patch_polys[j]
            if bx1[1] <= bx2[0] or bx2[1] <= bx1[0] or by1[1] <= by2[0] or by2[1] <= by1[0]:
                continue
            m2 = len(p2)
            for e1 in range(m1):
                a1, b1_pt = p1[e1], p1[(e1 + 1) % m1]
                for e2 in range(m2):
                    check(not segments_properly_intersect(a1, b1_pt, p2[e2], p2[(e2 + 1) % m2]),
                          "Distinct periodic Jordan polygons have crossing boundary segments")
            for v_pt in p1:
                check(not point_strictly_inside_simple_poly(v_pt, p2), "Polygon vertex lies strictly inside another polygon")
            for v_pt in p2:
                check(not point_strictly_inside_simple_poly(v_pt, p1), "Polygon vertex lies strictly inside another polygon")
            check(not point_strictly_inside_simple_poly(c1, p2), "Polygon interior overlaps another polygon")

    n_poly = len(polygons)
    ref_factors = [((i, white_id[v]), n_poly + j) for j, (i, v, _) in enumerate(white_ports)]
    for pid, poly in enumerate(polygons):
        ref_factors.append((poly["ports"], pid))

    return polygons, poly_pairs, ref_factors


# =============================================================================
# 3. Exact Integer Frontier DP & Exact 64-Bit Zeta-Mobius 3,879,876-Event Verifier
# =============================================================================

def encoded(rows):
    rows = np.asarray(rows, dtype=np.int64)
    count, n = rows.shape
    seen = np.full((count, 32), -1, dtype=np.int8)
    nxt = np.zeros(count, dtype=np.int8)
    out = np.empty_like(rows)
    ax = np.arange(count)
    for j in range(n):
        col = rows[:, j]
        fresh = seen[ax, col] < 0
        seen[ax[fresh], col[fresh]] = nxt[fresh]
        nxt += fresh
        out[:, j] = seen[ax, col]
    shifts = 4 * np.arange(n - 1, -1, -1, dtype=np.int64)
    return (out << shifts).sum(axis=1)


def compile_general_route(factors, codes12, nc_by_k):
    remaining = list(factors)
    use = Counter(v for vs, _ in remaining for v in vs)
    active = []
    labels = np.zeros((1, 0), dtype=np.int8)
    steps = []
    while remaining:
        def cost(f):
            vs = f[0]
            live = set(active) | set(vs)
            surv = sum(v < 12 or v not in vs or use[v] > 1 for v in live)
            return surv, len(live), len(vs)
        factor = min(remaining, key=cost)
        remaining.remove(factor)
        vs, key_id = factor
        new = [v for v in vs if v not in active]
        if new:
            first = labels.max(axis=1) + 1 if active else np.zeros(len(labels), dtype=np.int8)
            labels = np.column_stack([labels] + [first + i for i in range(len(new))])
            active.extend(new)
        use.subtract(vs)
        keep = [j for j, v in enumerate(active) if v < 12 or use[v]]
        check(len(keep) <= 16, "Frontier width exceeded 16")
        ix = [active.index(v) for v in vs]
        pats = nc_by_k[len(ix)]
        branches = []
        for pat in pats:
            work = labels.copy()
            blks = {}
            for pos_p, blk_id in enumerate(pat):
                blks.setdefault(blk_id, []).append(ix[pos_p])
            for grp in blks.values():
                if len(grp) >= 2:
                    target = work[:, grp[0], None]
                    merged = np.zeros_like(work, dtype=bool)
                    for col_j in grp:
                        merged |= work == work[:, col_j, None]
                    work = np.where(merged, target, work)
            branches.append(encoded(work[:, keep]))
        uniq, rev = np.unique(np.concatenate(branches), return_inverse=True)
        steps.append((key_id, rev.reshape(len(pats), -1).astype(np.int32), len(uniq)))
        active = [active[j] for j in keep]
        shifts = 4 * np.arange(len(keep) - 1, -1, -1, dtype=np.int64)
        labels = ((uniq[:, None] >> shifts) & 15).astype(np.int8)

    final = encoded(labels[:, [active.index(j) for j in range(12)]])
    order = np.argsort(codes12)
    idx = order[np.searchsorted(codes12[order], final)]
    check(np.array_equal(codes12[idx], final) and len(np.unique(idx)) == len(idx),
          "All nonzero DP terminal states must map bijectively into NC_12")
    return steps, idx


def build_detach_maps(k, nc_by_k):
    states = nc_by_k[k]
    st_to_idx = {st: i for i, st in enumerate(states)}
    maps = []
    for a in range(k):
        dm = []
        for st in states:
            raw = list(st)
            raw[a] = k + 1
            mp = {}
            cst = tuple(mp.setdefault(z, len(mp)) for z in raw)
            dm.append(st_to_idx[cst])
        maps.append(tuple(dm))
    return st_to_idx, tuple(maps)


# New comparison. The other end of each seam is a terminal of the
# adjacent cell. Peel a gate off that cell before conditioning on it.
GATE = Fraction(167, 200)
OTHER = (5, 8, 7, 10, 9, 0, 11, 2, 1, 4, 3, 6)


def verify_gates(cyclic, k_tris, kag_law, ref_factors, ref_laws, nc_by_k):
    for i, (v, w) in enumerate(cyclic):
        a, b = cyclic[OTHER[i]]
        shift = tuple(x-y for x, y in zip(w, a))
        check(shift == tuple(x-y for x, y in zip(v, b)), "Unmatched seam")
        dx, dy, dc = shift
        check(dc == 0 and key12(dx, dy) == 0 and (dx,dy) != (0,0), "Invalid neighbor")
        check(OTHER[OTHER[i]] == i, "Seam pairing is not an involution")
    # One terminal per boundary factor, even when two stubs lead to
    # the same neighboring tile. This proves simultaneous extraction.
    for factors, laws in [(k_tris, {0:kag_law}), (ref_factors, ref_laws)]:
        ports = []
        for vs, key in factors:
            edges = [v for v in vs if v < 12]
            check(len(edges) <= 1, "Shared boundary factor")
            if not edges:
                continue
            u, = edges
            ports.append(u)
            law = laws[key]
            detach = build_detach_maps(len(vs), nc_by_k)[1][vs.index(u)]

            def cut(x):
                out = [Fraction(0)] * len(x)
                for j, z in enumerate(x):
                    out[detach[j]] += z
                return out

            residual = [(x - (1-GATE)*y)/GATE for x,y in zip(law, cut(law))]
            check(min(residual) > 0 and sum(residual) == 1, "Invalid residual")
            check([GATE*x + (1-GATE)*y for x,y in zip(residual,cut(residual))]
                  == list(law), "Gate reconstruction failed")
        check(sorted(ports) == list(range(12)), "Terminal coverage")


def gate_maps(nc, codes):
    order = np.argsort(codes)
    maps = []
    for j in range(12):
        rows = nc.copy()
        rows[:, j] = 12
        detached = encoded(rows)
        dst = order[np.searchsorted(codes[order], detached)]
        check(np.array_equal(codes[dst], detached), "Detach outside NC")
        check(np.array_equal(dst[dst], dst), "Detach is not idempotent")
        maps.append(dst)
    check(len(maps) == 12, "Wrong number of gates")
    return maps


def exact_int_dp(route, laws_dict, n_nc, scale, gates):
    """100% exact arbitrary-precision integer DP, plus downward integer rounding onto `scale`."""
    steps, idx = route
    dist = np.ones(1, dtype=object)
    den = 1
    for law_id, maps, n in steps:
        weights = laws_dict[law_id]
        check(min(weights) > 0 and sum(weights) == 1, "Local factor law must be strictly positive and sum to 1")
        d = lcm(*(w.denominator for w in weights))
        den *= d
        dest = np.zeros(n, dtype=object)
        for positions, w in zip(maps, weights):
            wn = int(w * d)
            check(Fraction(wn, d) == w and wn > 0, "Exact integer scaling mismatch")
            np.add.at(dest, positions, dist * wn)
        dist = dest
    check(int(np.sum(dist)) == den, "Total exact probability mass must equal denominator")
    # Lift to the common terminal state space before attaching gates.
    all_mass = np.zeros(n_nc, dtype=object)
    all_mass[idx] = dist
    bare = np.array([(scale * int(v)) // den for v in all_mass], dtype=np.int64)
    for positions in gates:
        nxt = all_mass * GATE.numerator
        np.add.at(nxt, positions, all_mass * (GATE.denominator-GATE.numerator))
        all_mass = nxt
        den *= GATE.denominator
        check(int(np.sum(all_mass)) == den, "Gate mass mismatch")
    dist = all_mass
    idx = np.arange(n_nc)
    out = np.zeros(n_nc, dtype=np.int64)
    out[idx] = np.array([(scale * int(v)) // den for v in dist], dtype=np.int64)
    lost = scale - int(out.sum())
    check(0 <= lost < len(idx), "Downward-rounded missing mass out of bounds")
    exact_full = [Fraction(0)] * n_nc
    for pos_i, v in zip(idx.tolist(), dist.tolist()):
        exact_full[pos_i] = Fraction(int(v), den)
    return out, lost, exact_full, bare


class ExactBellEvents12:
    """Exact 64-bit integer Zeta-Mobius block-count evaluator over all 4,213,597 partitions of {0..11},
    verifying all 3,879,876 two-terminal exterior-wiring inequalities on NC_12."""

    def __init__(self, nc_arr):
        self.nc = nc_arr
        n = self.n = int(nc_arr.shape[1])
        check(n == 12 and len(nc_arr) == 208012, "NC_12 must have 208,012 states")
        self.layout = {}
        offset = 0
        for mask in range(1, 1 << n, 2):
            minima = [j for j in range(n) if mask & (1 << j)]
            free = [j for j in range(n) if j not in minima]
            mult = np.zeros(n, dtype=np.int32)
            sz = 1
            for j in free:
                mult[j] = sz
                sz *= sum(i < j for i in minima)
            self.layout[mask] = (minima, free, mult, offset, sz)
            offset += sz
        check(offset == 4213597, "Bell_12 must equal 4,213,597")
        self.total = offset
        self.coeff = np.zeros(offset, dtype=np.int64)
        self.steps = [[] for _ in range(n)]
        for mask, (mins, free, mult, start, num) in self.layout.items():
            k = len(mins)
            self.coeff[start : start + num] = 1 if k < 2 else ((-1) ** k) * factorial(k - 2)
            digit = np.zeros((n, num), dtype=np.int8)
            ranks = np.arange(num, dtype=np.int32)
            for a, j in enumerate(mins):
                digit[j] = a
            for j in free:
                digit[j] = (ranks // mult[j]) % sum(i < j for i in mins)
            for a, x_el in enumerate(mins[1:], 1):
                dst = self.layout[mask ^ (1 << x_el)]
                base = np.zeros(num, dtype=np.int32)
                slope = np.zeros(num, dtype=np.int32)
                for j in dst[1]:
                    dj = digit[j]
                    base += np.where(dj == a, 0, dj - (dj > a)).astype(np.int32) * int(dst[2][j])
                    slope += (dj == a).astype(np.int32) * int(dst[2][j])
                self.steps[x_el].append((slice(start, start + num), slice(dst[3], dst[3] + dst[4]), a, base, slope))

        self.state_ids = self.rank(self.nc)
        check(len(np.unique(self.state_ids)) == 208012, "NC_12 ranks in Bell_12 must be distinct")
        orig_l, merg_l, ext_l, bi_l, bj_l = [], [], [], [], []
        for i, j in combinations(range(n), 2):
            allowed = np.flatnonzero(self.nc.max(axis=1) >= j)
            blks = self.nc[allowed]
            orig_l.append(self.state_ids[allowed])
            merg_l.append(self.rank(np.where(blks == j, i, blks)))
            ext_l.append(allowed.astype(np.int32))
            bi_l.append(np.full(len(allowed), i, dtype=np.int8))
            bj_l.append(np.full(len(allowed), j, dtype=np.int8))
        self.origin = np.concatenate(orig_l)
        self.merged = np.concatenate(merg_l)
        self.ext_ids = np.concatenate(ext_l)
        self.bi = np.concatenate(bi_l)
        self.bj = np.concatenate(bj_l)
        check(len(self.origin) == 3879876, "Total non-crossing 2-terminal events on NC_12 must equal 3,879,876")

    def rank(self, rows):
        cnt, nn = rows.shape
        seen = np.full((cnt, nn), -1, dtype=np.int8)
        masks = np.zeros(cnt, dtype=np.int32)
        digits = np.empty_like(rows)
        rk = np.zeros(cnt, dtype=np.int8)
        ax = np.arange(cnt)
        for j, col in enumerate(rows.T):
            fresh = seen[ax, col] < 0
            seen[ax[fresh], col[fresh]] = rk[fresh]
            rk += fresh
            masks |= fresh.astype(np.int32) << j
            digits[:, j] = seen[ax, col]
        all_mult = np.zeros((1 << nn, nn), dtype=np.int32)
        starts = np.zeros(1 << nn, dtype=np.int32)
        for msk, (_, _, mult, st_o, _) in self.layout.items():
            all_mult[msk] = mult
            starts[msk] = st_o
        return starts[masks] + np.einsum("ij,ij->i", digits, all_mult[masks], dtype=np.int32)

    def eval_exact_int64(self, diff_int):
        # Overflow-free modulo-2^64 / signed-int64 guarantee:
        # Every final output entry is a partial sum of diff_int, bounded in magnitude by sum(|diff_int|).
        # Checking 12 * sum(|diff_int|) < 2^62 guarantees uniqueness in signed 64-bit integer arithmetic!
        l1_norm = sum(abs(int(x)) for x in diff_int.tolist())
        check(12 * l1_norm < (1 << 62), "L1 norm exceeds int64 unique-decoding bound")
        # Perform modulo 2^64 arithmetic cleanly in uint64, then reinterpret signed int64!
        with np.errstate(over="ignore"):
            h = np.zeros(self.total, dtype=np.uint64)
            h[self.state_ids] = diff_int.astype(np.int64).astype(np.uint64)
            for grp in self.steps:
                for sl, out_sl, choices, base, slope in grp:
                    dest = base
                    tgt = h[out_sl]
                    inc = h[sl]
                    for j in range(choices):
                        np.add.at(tgt, dest, inc)
                        if j + 1 < choices:
                            dest = dest + slope
            h *= self.coeff.astype(np.uint64)
            for grp in reversed(self.steps):
                for sl, out_sl, choices, base, slope in grp:
                    dest = base
                    par = h[out_sl]
                    for j in range(choices):
                        h[sl] += par[dest]
                        if j + 1 < choices:
                            dest = dest + slope
            tot_u64 = np.uint64(np.int64(int(diff_int.sum())))
            res_u64 = tot_u64 + h[self.merged] - h[self.origin]
        return res_u64.view(np.int64)


def verify_exact_union_find_event(nc_arr, q_ext, bi, bj, diff_int, exact_r, exact_k, direction, zeta_val):
    """Independent direct 12-terminal union-find cross-check on both int64 and unrounded exact Fractions!"""
    target_v = int(np.flatnonzero(q_ext == bj)[0])
    ext_blks = [np.flatnonzero(q_ext == b) for b in range(int(q_ext.max()) + 1)]
    ext_multi = [inds for inds in ext_blks if len(inds) >= 2]

    reach = np.zeros((len(nc_arr), 12), dtype=bool)
    reach[:, q_ext == bi] = True
    for _ in range(6):
        blk_hit = np.zeros(len(nc_arr), dtype=np.int32)
        for v in range(12):
            blk_hit |= reach[:, v].astype(np.int32) << nc_arr[:, v]
        new_reach = np.zeros_like(reach)
        for v in range(12):
            new_reach[:, v] = ((blk_hit >> nc_arr[:, v]) & 1) != 0
        for inds in ext_multi:
            any_in = new_reach[:, inds[0]].copy()
            for idx_v in inds[1:]:
                any_in |= new_reach[:, idx_v]
            for idx_v in inds:
                new_reach[:, idx_v] = any_in
        if np.array_equal(new_reach, reach):
            break
        reach = new_reach

    hit_states = np.flatnonzero(reach[:, target_v])
    direct_int = int(diff_int[hit_states].sum())
    check(direct_int == int(zeta_val), f"Zeta-Mobius vs direct union-find int64 mismatch: {zeta_val} != {direct_int}")

    # Also verify strict positivity in unrounded exact Fraction arithmetic!
    if direction == "lo":
        exact_diff = sum((exact_r[i] - exact_k[i] for i in hit_states.tolist()), Fraction(0))
    else:
        exact_diff = sum((exact_k[i] - exact_r[i] for i in hit_states.tolist()), Fraction(0))
    check(exact_diff > 0, f"Unrounded exact Fraction inequality failed at audited event: {exact_diff}")


def verify_endpoint(direction, w_data, tile, T_set, black, white, cyclic, boundary_id, k_tris, nc_arr, codes12, nc_by_k, k_route, bell_ev):
    t0 = time.time()
    p_q = Fraction(w_data["p"])
    check(Fraction(0) < p_q < Fraction(1), "Endpoint p must lie in (0, 1)")
    den = int(w_data["den"])
    check(den > 0, "Witness denominator must be positive")
    delta = Fraction(w_data["delta"])
    check(delta < 0 if direction == "lo" else delta > 0, "Perturbation delta has wrong sign for direction")

    h_val = int(w_data["h"])
    orbits = [int(x) for x in w_data["orbits"]]
    polygons, poly_pairs, ref_factors = build_and_verify_fused_polygons(
        T_set, black, white, cyclic, boundary_id, h_val, orbits
    )

    t_q = [Fraction(int(num), den) for num in w_data["t_nums"]]
    check(len(t_q) == 6 and all(Fraction(0) < x < Fraction(1) for x in t_q), "All 6 boundary spokes must lie in (0, 1)")

    dmaps = {3: build_detach_maps(3, nc_by_k), 5: build_detach_maps(5, nc_by_k)}
    sym_q = {}
    for pid_str, nums in w_data["sym_nums"].items():
        pid = int(pid_str)
        k = polygons[pid]["k"]
        check(len(nums) == len(nc_by_k[k]), "Polygon weight vector length mismatch")
        arr = [Fraction(int(v), den) for v in nums]
        check(min(arr) > 0 and sum(arr) == 1, f"Unperturbed law Q_{pid} must be strictly positive and normalized")
        sym_q[pid] = arr
    check(set(sym_q.keys()) == set(range(len(polygons))), "Missing polygon laws in witness")

    # 1. Verify exact planar Kreweras self-duality Q_{pid2}[dperm[s]] == Q_{pid1}[s] for every polygon pair!
    for pid1, pid2, dperm in poly_pairs:
        q1, q2 = sym_q[pid1], sym_q[pid2]
        for s_i, ds_i in enumerate(dperm.tolist()):
            check(q2[ds_i] == q1[s_i], f"Kreweras self-duality failed on polygon pair ({pid1}, {pid2})")

    # 2. Construct perturbed effective laws P_P (shifting delta from Empty to Full), deconvolve local laws L_P,
    #    and verify directly in exact Fraction arithmetic that forward boundary-spoke thinning of L_P equals P_P!
    n_poly = len(polygons)
    laws_q = {}
    for pid, poly in enumerate(polygons):
        k = poly["k"]
        st_to_idx, detach_k = dmaps[k]
        e_idx = st_to_idx[tuple(range(k))]
        f_idx = st_to_idx[(0,) * k]

        eff = list(sym_q[pid])
        eff[e_idx] -= delta
        eff[f_idx] += delta
        check(min(eff) > 0 and sum(eff) == 1, f"Perturbed effective law P_{pid} must be strictly positive and sum to 1")

        # Deconvolve across boundary spokes
        loc = list(eff)
        for a, g_idx in enumerate(poly["spokes"]):
            if g_idx is not None:
                ua = t_q[g_idx]
                inv_u = Fraction(1, 1) / ua
                one_m = (1 - ua) * inv_u
                nxt = [v * inv_u for v in loc]
                dm_a = detach_k[a]
                for s_i, v in enumerate(loc):
                    nxt[dm_a[s_i]] -= one_m * v
                loc = nxt
        check(min(loc) > 0 and sum(loc) == 1, f"Local deconvolved law L_{pid} must be strictly positive and sum to 1")

        # Direct forward spoke-thinning verification: thin_forward(loc) == eff identically in Fraction arithmetic!
        reconstructed = list(loc)
        for a, g_idx in enumerate(poly["spokes"]):
            if g_idx is not None:
                ua = t_q[g_idx]
                qa = 1 - ua
                nxt = [ua * v for v in reconstructed]
                dm_a = detach_k[a]
                for s_i, v in enumerate(reconstructed):
                    nxt[dm_a[s_i]] += qa * v
                reconstructed = nxt
        check(reconstructed == eff, f"Forward spoke thinning of L_{pid} failed to recover P_{pid}")
        laws_q[pid] = tuple(loc)

    for k_sp in range(6):
        laws_q[n_poly + k_sp] = (t_q[k_sp], 1 - t_q[k_sp])

    # 3. Compile reference DP route, run exact integer DPs, and evaluate all 3,879,876 exterior 2-terminal events!
    r_route = compile_general_route(ref_factors, codes12, nc_by_k)
    scale = 1 << 56
    q_q = 1 - p_q
    kag_law_q = tuple(
        q_q**3 if max(s) + 1 == 3 else (p_q * q_q**2 if max(s) + 1 == 2 else 3 * p_q**2 * q_q + p_q**3)
        for s in nc_by_k[3]
    )
    verify_gates(cyclic, k_tris, kag_law_q, ref_factors, laws_q, nc_by_k)
    gates = gate_maps(nc_arr, codes12)
    k_int, lk, exact_k, bare_k = exact_int_dp(k_route, {0: kag_law_q}, len(nc_arr), scale, gates)
    r_int, lr, exact_r, bare_r = exact_int_dp(r_route, laws_q, len(nc_arr), scale, gates)
    diff_int = (r_int - k_int) if direction == "lo" else (k_int - r_int)

    # Negative control using the same optimized laws without the exterior gates.
    raw = bare_r - bare_k if direction == 'lo' else bare_k - bare_r
    budget = 2*scale - int(bare_k.sum()) - int(bare_r.sum())
    failures = int(np.count_nonzero(bell_ev.eval_exact_int64(raw) < -budget))
    check(failures > 0, "Expected an obstruction to bare-cell substitution")
    print(direction, "strictly reversed bare-cell comparisons", failures, file=sys.stderr)
    vals_int = bell_ev.eval_exact_int64(diff_int)
    check(len(vals_int) == 3879876, "Expected 3,879,876 event evaluations")
    min_idx = int(np.argmin(vals_int))
    min_int = int(vals_int[min_idx])
    margin_int = min_int - (lk + lr)
    check(margin_int > 0, f"[{direction}] Exact integer margin <= 0: min_int={min_int}, lk+lr={lk+lr}")

    # 4. Independent direct union-find + unrounded exact Fraction audit on the global minimum event + 8 tightest events!
    print("critical exterior", nc_arr[bell_ev.ext_ids[min_idx]].tolist(),
          "blocks", int(bell_ev.bi[min_idx]), int(bell_ev.bj[min_idx]),
          "min, losses", min_int, lk, lr, file=sys.stderr)
    tightest_8 = np.argpartition(vals_int, 8)[:8].tolist()
    for ev_i in tightest_8:
        verify_exact_union_find_event(
            nc_arr, nc_arr[bell_ev.ext_ids[ev_i]], int(bell_ev.bi[ev_i]), int(bell_ev.bj[ev_i]),
            diff_int, exact_r, exact_k, direction, int(vals_int[ev_i]),
        )

    print(
        f"[{direction.upper()}] Certified p = {w_data['p']} ({p_q}): all 3,879,876 NC_12 events strict, "
        f"margin = +{margin_int:,} / 2^56 (in {time.time() - t0:.2f}s)",
        file=sys.stderr,
    )
    return p_q, w_data["p"]


def main():
    t_start = time.time()
    tile, T_set, black, white, cyclic, boundary_id, k_tris = build_base_coronene()
    nc_by_k = {
        2: list(noncrossing_partitions(2)),
        3: list(noncrossing_partitions(3)),
        5: list(noncrossing_partitions(5)),
        12: list(noncrossing_partitions(12)),
    }
    check(len(nc_by_k[2]) == 2 and len(nc_by_k[3]) == 5 and len(nc_by_k[5]) == 42 and len(nc_by_k[12]) == 208012,
          "Catalan state table size mismatch")
    nc_arr = np.array(nc_by_k[12], dtype=np.int8)
    codes12 = encoded(nc_arr)
    k_route = compile_general_route(k_tris, codes12, nc_by_k)
    bell_ev = ExactBellEvents12(nc_arr)
    print(f"Compiled coronene geometry, Kagome DP, and Bell_12 transform in {time.time() - t_start:.2f}s", file=sys.stderr)

    p_lo, lo_str = verify_endpoint("lo", WITNESSES["lo"], tile, T_set, black, white, cyclic, boundary_id, k_tris, nc_arr, codes12, nc_by_k, k_route, bell_ev)
    p_hi, hi_str = verify_endpoint("hi", WITNESSES["hi"], tile, T_set, black, white, cyclic, boundary_id, k_tris, nc_arr, codes12, nc_by_k, k_route, bell_ev)
    check(p_lo < p_hi, "Lower bound must be strictly less than upper bound")
    check(Fraction(lo_str) == p_lo and Fraction(hi_str) == p_hi, "Endpoint string representation mismatch")

    print(f"Total exact verification time: {time.time() - t_start:.2f}s", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
