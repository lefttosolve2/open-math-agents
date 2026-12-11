"""Certified upper bound for the fewest faces of a homogeneous mono-monostatic polyhedron.

The polyhedron is P = {x in R^3 : A_f x + B_f y + C_f z <= D_f, f = 1..F} with the integer rows of PLANES.
TRIPLES lists, for every vertex, the three planes that meet there (a certificate: it is CHECKED, not trusted).
Everything below is exact integer / rational arithmetic (Python int and fractions.Fraction); no float is used.

What is proved, in this order:
  1. every listed triple has independent normals; its intersection point v is a rational point that lies on
     exactly its three planes and strictly inside all the other half-spaces  (v is a simple vertex of P);
  2. for every listed vertex and each of the three plane pairs through it there is exactly one other listed
     vertex on the same pair, so each of its three edges ends at a listed vertex.  Since the graph of a
     polyhedron is connected, the list is the complete vertex set, P has no unbounded edge, hence P is a
     bounded convex polytope and P = conv(vertices);
  3. every plane carries a cycle of at least three vertices, so all F planes are facets, pairwise distinct;
  4. the centroid G of the uniform solid, from the exact tetrahedra (O, v_0, v_i, v_{i+1}) over a fan
     triangulation of every face (O = origin, which is strictly inside because all D_f > 0);
  5. faces: the foot of G on the plane of f is strictly inside f (stable) or strictly violates another
     half-space (not an equilibrium); never on the boundary.  Exactly one face is stable;
  6. vertices: v is unstable iff <v - G, w - v> < 0 for every other vertex w.  Every vertex but one has a
     neighbour w with <v - G, w - v> > 0 (so v - G is outside the closed normal cone: no equilibrium and not
     degenerate); the remaining vertex satisfies the strict inequality against all other vertices.
     Exactly one vertex is unstable;
  7. edges: the foot p of G on the line of the edge is never an end point; the edge is a saddle iff p is
     strictly between the end points and p - G = alpha n_f + beta n_g with alpha, beta > 0 (n_f, n_g the
     outward normals of its two faces).  No edge is a saddle.
Then the program prints the interval [6, F]: 6 is the lower bound quoted in the problem statement
(arXiv:2401.17906), F is the number of faces of the verified mono-monostatic polyhedron.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations

PLANES = [
    (-8190303, -66262236, 43836178, 100000000),
    (-39517680, 2326772, 71365699, 100000000),
    (-45371403, -56175837, 32497474, 100000000),
    (-45595611, -35314726, 53449054, 100000000),
    (4751009, -78455627, 24365684, 100000000),
    (-46927003, 16249622, 65626177, 100000000),
    (-46441886, -63164479, 15334001, 100000000),
    (-63803574, -8201544, 49480383, 100000000),
    (-46812243, 37357932, 58477699, 100000000),
    (-11569973, -75139146, 8867762, 100000000),
    (-81161499, -55987618, -27300139, 100000000),
    (14516280, -76066714, -20866474, 100000000),
    (-78098808, -50108032, -45439617, 100000000),
    (27271773, -72106522, -29297327, 100000000),
    (-47686087, -66325423, -5677334, 100000000),
    (-56935179, -16780825, 53843143, 100000000),
    (-19103762, -72290390, 15849226, 100000000),
    (-80016730, -54609557, -33530547, 100000000),
    (-11341683, -69225602, 35850302, 100000000),
    (2064528, -78628462, 6677509, 100000000),
    (45732177, -85218575, -10787994, 100000000),
    (-19972702, -45814657, 61421928, 100000000),
    (-64288706, 20601963, 45987679, 100000000),
    (-70985258, -59698183, -19428598, 100000000),
    (10569851, -80438675, 360131, 100000000),
    (-48504498, -24058015, 57526203, 100000000),
    (-32818702, -26752989, 66795981, 100000000),
    (-18956485, -37875752, 68649030, 100000000),
    (-16937576, -70383511, 26319099, 100000000),
    (-65750830, -35854397, -73893400, 100000000),
    (-13601908, 26233363, -104278658, 100000000),
    (-24044975, 33704298, -99514034, 100000000),
    (-40628308, -6642017, -98694488, 100000000),
    (15777732, 64387298, -87713574, 100000000),
    (-12749819, -52229244, 59011102, 100000000),
    (-27287495, 9396061, -103714111, 100000000),
    (-22737037, 14944628, -104408945, 100000000),
    (-18168320, 20563463, -104599886, 100000000),
    (-6842368, 35032909, -102685413, 100000000),
    (-2773648, 40150216, -101210951, 100000000),
    (5052654, 50164407, -97011289, 100000000),
    (8772972, 55019629, -94307193, 100000000),
    (12353468, 59766364, -91205139, 100000000),
    (-36253817, -1416814, -100847210, 100000000),
    (-31800611, 3934848, -102523567, 100000000),
    (-46198887, -59627636, 24405816, 100000000),
    (108492084, -103266555, 9702060, 100000000),
    (-45534553, -51679615, 39621626, 100000000),
    (-35965256, -12873892, 70393227, 100000000),
    (-47477419, 30553983, -89944258, 100000000),
    (-15628277, 109788583, 26940062, 100000000),
    (19031965, 68868665, -83838937, 100000000),
    (-74657522, -45754733, -56155408, 100000000),
    (3969986, 79239314, 84945967, 100000000),
    (17982319, 56955147, 100905885, 100000000),
    (-51217007, -43293252, 44030112, 100000000),
    (50112865, 3834823, 108630529, 100000000),
    (-30767834, -54886337, 44894983, 100000000),
    (-66221516, -41680576, 28444843, 100000000),
    (-72541891, 671163, 40343834, 100000000),
    (11968988, 78729593, -76755108, 100000000),
    (-83186003, 4476407, 21141860, 100000000),
    (15488043, 73935208, -80481920, 100000000),
    (-36167453, 34747872, -94489911, 100000000),
    (-11810294, 31837250, -103102858, 100000000),
    (-1119706, 94798513, -58617816, 100000000),
    (61500388, -16268709, 102787579, 100000000),
    (55609554, -5766779, 106434097, 100000000),
    (35309517, 28840746, 109380707, 100000000),
    (-6462390, 100891217, -47893895, 100000000),
    (-29999131, 96359154, -43955354, 100000000),
    (-49341049, 84792553, -44547596, 100000000),
    (7142788, 74225072, 89475458, 100000000),
    (-8941447, 103420143, -42232700, 100000000),
    (-14965353, 110380041, -17951932, 100000000),
    (-16951749, 112030307, 7636028, 100000000),
    (-70037557, -41586873, -65693952, 100000000),
    (-14405803, 81085161, -71868169, 100000000),
    (-1772474, 88151221, 75041071, 100000000),
    (14160030, 63068139, 97506687, 100000000),
    (30657473, 36494050, 108116197, 100000000),
    (10525490, 68816195, 93692763, 100000000),
    (-16830435, 112116477, 1186165, 100000000),
    (-53120644, -21431258, -89443589, 100000000),
    (-56963082, -25939790, -85516208, 100000000),
    (-60626946, -30228610, -81182762, 100000000),
    (-15832091, 111290859, -11630814, 100000000),
    (26225402, 43685722, 106252962, 100000000),
    (5119088, 87405897, -68294026, 100000000),
    (-22554030, -23763868, 73036720, 100000000),
    (-12670487, 107561032, -30285481, 100000000),
    (-44918977, -11743261, -96064319, 100000000),
    (-13885721, 109139281, -24172818, 100000000),
    (-49090273, -16679915, -92975989, 100000000),
    (-16868075, 111602993, 14095120, 100000000),
    (1717936, 91233296, -63650918, 100000000),
    (-8859193, 98971053, 58131894, 100000000),
    (-11424739, 105578746, -36421640, 100000000),
    (-12377728, 104404974, 45858122, 100000000),
    (-16457215, 111870958, -5231806, 100000000),
    (-10672881, 101891679, 52040987, 100000000),
    (998555, 83879250, 80125267, 100000000),
    (-14771944, 108344756, 33322020, 100000000),
    (1209343, 45218509, -99309804, 100000000),
    (-3912278, 98017309, -53359453, 100000000),
    (22003609, 50446081, 103863553, 100000000),
    (-77545808, 40004992, 10316551, 100000000),
    (-71267680, 32621295, 31457467, 100000000),
    (-58549455, 27711598, -83089983, 100000000),
    (83897468, -56675975, 73607753, 100000000),
    (-16244316, 110887579, 20508358, 100000000),
    (-94309085, 16671818, -25204981, 100000000),
    (-6889645, 95656863, 64075097, 100000000),
    (75083166, -40342331, 88526518, 100000000),
    (67935143, -27560165, 97150693, 100000000),
    (-4401821, 92100989, 69651621, 100000000),
    (-78910345, 23549054, -62316150, 100000000),
    (-87774636, 20408598, -47184083, 100000000),
    (-69015128, 26070987, -73893754, 100000000),
    (-13680941, 106552425, 39634291, 100000000),
    (8504324, 83237047, -72672359, 100000000),
    (44926912, 12722025, 109723198, 100000000),
    (40002732, 21010744, 109930549, 100000000),
]

TRIPLES = [
    (0, 2, 18), (0, 2, 47), (0, 4, 18), (0, 4, 46), (0, 34, 57), (0, 34, 109), (0, 46, 109), (0, 47, 57),
    (1, 5, 7), (1, 5, 54), (1, 7, 15), (1, 15, 48), (1, 48, 68), (1, 54, 105), (1, 68, 80), (1, 80, 87),
    (1, 87, 105), (2, 18, 45), (2, 45, 58), (2, 47, 58), (3, 25, 26), (3, 25, 55), (3, 26, 27), (3, 27, 55),
    (4, 6, 16), (4, 6, 28), (4, 9, 14), (4, 9, 19), (4, 14, 16), (4, 18, 28), (4, 19, 46), (5, 7, 59),
    (5, 8, 22), (5, 8, 72), (5, 22, 59), (5, 54, 79), (5, 72, 81), (5, 79, 81), (6, 10, 23), (6, 10, 45),
    (6, 14, 16), (6, 14, 23), (6, 18, 28), (6, 18, 45), (7, 15, 58), (7, 58, 59), (8, 22, 107), (8, 53, 72),
    (8, 53, 101), (8, 78, 101), (8, 78, 115), (8, 107, 112), (8, 112, 115), (9, 14, 19), (10, 17, 46), (10, 17, 111),
    (10, 23, 46), (10, 45, 58), (10, 58, 61), (10, 61, 111), (11, 12, 17), (11, 12, 52), (11, 17, 20), (11, 20, 76),
    (11, 52, 76), (12, 17, 111), (12, 52, 117), (12, 111, 117), (13, 29, 76), (13, 29, 85), (13, 46, 76), (13, 46, 85),
    (14, 19, 24), (14, 23, 24), (15, 25, 48), (15, 25, 55), (15, 55, 58), (17, 20, 46), (19, 24, 46), (20, 46, 76),
    (21, 27, 34), (21, 27, 55), (21, 34, 47), (21, 47, 55), (22, 59, 107), (23, 24, 46), (25, 26, 48), (26, 27, 89),
    (26, 48, 89), (27, 34, 114), (27, 56, 67), (27, 56, 89), (27, 66, 67), (27, 66, 114), (29, 76, 117), (29, 85, 116),
    (29, 116, 117), (30, 31, 37), (30, 31, 64), (30, 37, 46), (30, 38, 46), (30, 38, 64), (31, 36, 37), (31, 36, 63),
    (31, 39, 64), (31, 39, 103), (31, 63, 77), (31, 77, 103), (32, 43, 46), (32, 43, 49), (32, 46, 91), (32, 49, 108),
    (32, 91, 108), (33, 42, 46), (33, 42, 62), (33, 46, 51), (33, 51, 62), (34, 47, 57), (34, 109, 113), (34, 113, 114),
    (35, 36, 46), (35, 36, 63), (35, 44, 46), (35, 44, 49), (35, 49, 63), (36, 37, 46), (38, 39, 46), (38, 39, 64),
    (39, 46, 103), (40, 41, 46), (40, 41, 77), (40, 46, 103), (40, 77, 103), (41, 42, 46), (41, 42, 77), (42, 60, 62),
    (42, 60, 77), (43, 44, 46), (43, 44, 49), (46, 51, 109), (46, 83, 84), (46, 83, 93), (46, 84, 85), (46, 91, 93),
    (47, 55, 58), (48, 68, 122), (48, 89, 122), (49, 63, 71), (49, 71, 108), (50, 102, 106), (50, 102, 120), (50, 106, 110),
    (50, 110, 120), (51, 54, 79), (51, 54, 87), (51, 56, 67), (51, 56, 121), (51, 62, 72), (51, 67, 114), (51, 68, 80),
    (51, 68, 122), (51, 72, 79), (51, 80, 87), (51, 109, 113), (51, 113, 114), (51, 121, 122), (52, 76, 117), (53, 62, 72),
    (53, 62, 101), (54, 87, 105), (56, 89, 121), (58, 59, 61), (59, 61, 107), (60, 62, 101), (60, 77, 120), (60, 78, 100),
    (60, 78, 101), (60, 100, 120), (61, 106, 107), (61, 106, 111), (63, 71, 77), (65, 77, 95), (65, 77, 104), (65, 86, 99),
    (65, 86, 104), (65, 88, 95), (65, 88, 110), (65, 99, 110), (66, 67, 114), (69, 70, 73), (69, 70, 104), (69, 73, 92),
    (69, 74, 92), (69, 74, 104), (70, 71, 77), (70, 71, 86), (70, 73, 97), (70, 74, 86), (70, 74, 92), (70, 77, 104),
    (70, 90, 92), (70, 90, 97), (71, 75, 82), (71, 75, 94), (71, 82, 99), (71, 86, 99), (71, 94, 106), (71, 106, 111),
    (71, 108, 118), (71, 111, 117), (71, 116, 117), (71, 116, 118), (72, 79, 81), (73, 90, 92), (73, 90, 97), (74, 86, 104),
    (75, 82, 110), (75, 94, 110), (77, 88, 95), (77, 88, 120), (78, 100, 115), (82, 99, 110), (83, 84, 118), (83, 93, 118),
    (84, 85, 118), (85, 116, 118), (88, 110, 120), (89, 121, 122), (91, 93, 108), (93, 108, 118), (94, 106, 110), (96, 100, 107),
    (96, 100, 115), (96, 107, 112), (96, 112, 115), (98, 100, 107), (98, 100, 119), (98, 106, 107), (98, 106, 119), (100, 102, 119),
    (100, 102, 120), (102, 106, 119),
]


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def main():
    F = len(PLANES)
    N = [tuple(p[:3]) for p in PLANES]
    D = [p[3] for p in PLANES]
    assert all(isinstance(x, int) for p in PLANES for x in p) and all(d > 0 for d in D)
    # distinct planes: no two rows are positive multiples of each other
    for f, g in combinations(range(F), 2):
        c = cross(N[f], N[g])
        assert c != (0, 0, 0) or dot(N[f], N[g]) < 0, "parallel planes with the same orientation"

    # 1. vertices as homogeneous integer points (X, Y, Z, W), W > 0:  v = (X, Y, Z) / W
    assert len(set(tuple(sorted(t)) for t in TRIPLES)) == len(TRIPLES)
    verts = []
    for (i, j, k) in TRIPLES:
        assert len({i, j, k}) == 3
        w = det3(N[i], N[j], N[k])
        assert w != 0, "dependent normals"
        cjk, cki, cij = cross(N[j], N[k]), cross(N[k], N[i]), cross(N[i], N[j])
        x = tuple(D[i] * cjk[t] + D[j] * cki[t] + D[k] * cij[t] for t in range(3))
        if w < 0:
            w, x = -w, tuple(-c for c in x)
        verts.append((x[0], x[1], x[2], w))
    for vi, (x, y, z, w) in enumerate(verts):
        on = set(TRIPLES[vi])
        for f in range(F):
            lhs = N[f][0] * x + N[f][1] * y + N[f][2] * z - D[f] * w
            if f in on:
                assert lhs == 0
            else:
                assert lhs < 0, "vertex outside a half-space or not simple"
    V = len(verts)

    # 2. every edge (plane pair) has exactly two listed vertices
    pair = {}
    for vi, t in enumerate(TRIPLES):
        for e in combinations(sorted(t), 2):
            pair.setdefault(e, []).append(vi)
    assert all(len(v) == 2 for v in pair.values()), "an edge does not end at a listed vertex"
    E = len(pair)
    assert V - E + F == 2
    # connectivity of the listed graph (not needed for the argument, a cheap sanity check)
    adj = [[] for _ in range(V)]
    for a, b in pair.values():
        adj[a].append(b)
        adj[b].append(a)
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for q in adj[u]:
            if q not in seen:
                seen.add(q)
                stack.append(q)
    assert len(seen) == V

    # 3. face cycles
    on_face = [[] for _ in range(F)]
    for vi, t in enumerate(TRIPLES):
        for f in t:
            on_face[f].append(vi)
    cycles = []
    for f in range(F):
        vs = on_face[f]
        assert len(vs) >= 3, "plane is not a facet"
        nb = {v: [] for v in vs}
        for e, (a, b) in pair.items():
            if f in e:
                nb[a].append(b)
                nb[b].append(a)
        assert all(len(x) == 2 for x in nb.values())
        cyc = [vs[0], nb[vs[0]][0]]
        while True:
            a, b = nb[cyc[-1]]
            nxt = a if a != cyc[-2] else b
            if nxt == cyc[0]:
                break
            cyc.append(nxt)
        assert len(cyc) == len(vs), "face boundary is not a single cycle"
        cycles.append(cyc)

    # 4. exact centroid.  For the tetrahedron (O, p, q, r): 6 vol = |det|, centroid = (p + q + r) / 4.
    P3 = [(Fraction(x, w), Fraction(y, w), Fraction(z, w)) for (x, y, z, w) in verts]
    vol6 = Fraction(0)
    mom = [Fraction(0), Fraction(0), Fraction(0)]
    for f in range(F):
        cyc = cycles[f]
        p = P3[cyc[0]]
        sign = 0
        for a, b in zip(cyc[1:-1], cyc[2:]):
            q, r = P3[a], P3[b]
            d = det3(p, q, r)
            assert d != 0
            s = 1 if d > 0 else -1
            assert sign in (0, s), "face polygon is not convex in its cyclic order"
            sign = s
            d = abs(d)
            vol6 += d
            for t in range(3):
                mom[t] += d * (p[t] + q[t] + r[t])
    assert vol6 > 0
    G = tuple(m / (4 * vol6) for m in mom)
    # common denominator: G = (gx, gy, gz) / gw
    gw = 1
    for c in G:
        gw = gw * c.denominator // _gcd(gw, c.denominator)
    g = tuple(int(c * gw) for c in G)
    for f in range(F):
        assert dot(N[f], g) < D[f] * gw, "centroid not strictly inside"

    # 5. faces.  foot = G + lam n_f,  lam = (D_f - n_f.G) / |n_f|^2.  With the positive factor gw*|n_f|^2:
    #    n_j.foot - D_j  has the sign of  (n_j.g - D_j gw) |n_f|^2 + (D_f gw - n_f.g) (n_j.n_f)
    stable = []
    for f in range(F):
        nf2 = dot(N[f], N[f])
        slack_f = D[f] * gw - dot(N[f], g)
        vals = [(dot(N[j], g) - D[j] * gw) * nf2 + slack_f * dot(N[j], N[f]) for j in range(F) if j != f]
        worst = max(vals)
        assert worst != 0, "degenerate face"
        if worst < 0:
            stable.append(f)
    assert len(stable) == 1, "not exactly one stable face"

    # 6. vertices.  <v - G, w - v> with v = x/wv, w = y/ww, G = g/gw; positive factor wv^2 ww gw:
    #    (x gw - g wv) . (y wv - x ww)
    #    A vertex with one w giving a positive value is not an equilibrium (v - G is outside the closed normal
    #    cone, so it is not on its boundary either).  The neighbours are tried first as witnesses; a vertex
    #    without a positive neighbour is tested against ALL other vertices, as in the definition.
    unstable = []
    for a in range(V):
        xa = verts[a][:3]
        wa = verts[a][3]
        u = tuple(xa[t] * gw - g[t] * wa for t in range(3))
        ux = dot(u, xa)
        if any(dot(u, verts[b][:3]) * wa - ux * verts[b][3] > 0 for b in adj[a]):
            continue
        worst = max(dot(u, verts[b][:3]) * wa - ux * verts[b][3] for b in range(V) if b != a)
        assert worst != 0, "degenerate vertex"
        if worst < 0:
            unstable.append(a)
    assert len(unstable) == 1, "not exactly one unstable vertex"

    # 7. edges, in integers.  End points P = x_a / w_a, Q = x_b / w_b.  With E = x_b w_a - x_a w_b (a positive
    #    multiple of Q - P) and gp = g w_a - x_a gw (a positive multiple of G - P):
    #      tau = <G - P, Q - P> / |Q - P|^2 = tn / td,   tn = (gp.E) w_b,   td = gw (E.E) > 0,
    #      foot - G  is a positive multiple of  r = tn gw E - td w_b gp   (it is normal to the edge),
    #      r = alpha n_f + beta n_h  with  alpha ~ (r.n_f)|n_h|^2 - (r.n_h)(n_f.n_h),  beta ~ (r.n_h)|n_f|^2 - (r.n_f)(n_f.n_h)
    #    (both up to the positive Gram determinant).
    saddles = 0
    for (f, h), (a, b) in pair.items():
        xa, wa = verts[a][:3], verts[a][3]
        xb, wb = verts[b][:3], verts[b][3]
        Evec = tuple(xb[t] * wa - xa[t] * wb for t in range(3))
        gp = tuple(g[t] * wa - xa[t] * gw for t in range(3))
        tn = dot(gp, Evec) * wb
        td = gw * dot(Evec, Evec)
        assert td > 0 and tn != 0 and tn != td, "degenerate edge"
        if not (0 < tn < td):
            continue
        r = tuple(tn * gw * Evec[t] - td * wb * gp[t] for t in range(3))
        nf, nh = N[f], N[h]
        a11, a12, a22 = dot(nf, nf), dot(nf, nh), dot(nh, nh)
        assert a11 * a22 - a12 * a12 > 0
        b1, b2 = dot(r, nf), dot(r, nh)
        alpha = b1 * a22 - b2 * a12
        beta = a11 * b2 - a12 * b1
        if alpha > 0 and beta > 0:
            saddles += 1
    assert saddles == 0, "there is a saddle"

    print("faces %d, edges %d, vertices %d; stable face %d, unstable vertex %d, saddles %d"
          % (F, E, V, stable[0], unstable[0], saddles), file=sys.stderr)
    return F


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


if __name__ == "__main__":
    faces = main()
    print(json.dumps({"interval": ["6", str(faces)]}))
