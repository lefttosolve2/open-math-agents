"""Exact integer certification of a homogeneous mono-monostatic convex polyhedron with 113 faces.
P = {x : (B_NUM[i] / B_DEN) . x <= 1}.  Python standard library only, integer arithmetic only."""
from math import gcd
import json
import sys

B_DEN = 10000000
BOUND_IDX = (74, 98, 2, 12)
B_NUM = [
    (-2323411, -1058920, -9668529),
    (-4835366, 2624272, -6082524),
    (-5445547, 4232255, -3988867),
    (-2355470, 6288269, 3578721),
    (-2715716, 534242, 4725930),
    (389568, 5319713, 5291010),
    (6831091, 1661332, 898061),
    (-3919867, -1278559, 3105274),
    (-1810042, -3198998, 4349429),
    (-844999, -6151260, 2582368),
    (-2750399, -4450779, 2258237),
    (-3503835, -3431611, -782949),
    (-3765833, -2661363, 2206582),
    (-5274287, 3584976, -4909454),
    (-4427412, 6254249, 916267),
    (-4169804, 6325485, 1371054),
    (-2287381, -4328833, -798918),
    (-3897213, 6371104, 1799805),
    (6631809, 400114, 2935325),
    (-3612011, 6392972, 2203797),
    (-3316204, 6392728, 2584010),
    (138340, -6323561, 2493720),
    (-2686737, 6339174, 3271248),
    (-1637883, -5169948, 708451),
    (-5084408, 5857457, -620499),
    (4000815, -5443096, 1860300),
    (6468802, 616254, 3274158),
    (7052208, -409231, 1445390),
    (-3012469, 6371040, 2941977),
    (6890738, -13498, 2212148),
    (-1678880, 6135406, 4128413),
    (6984245, -212774, 1832632),
    (-298628, 5646738, 4980946),
    (7032216, 810091, 942964),
    (-2497212, -4055624, -1222610),
    (3442687, -5733296, 1989773),
    (4370158, -5198844, 1780657),
    (2836944, -5987250, 2084724),
    (-990612, 5919874, 4594585),
    (1064476, 4939519, 5530360),
    (-4210649, -2546937, 873984),
    (5597088, 1444918, 4502506),
    (6772742, 189863, 2580956),
    (-1335651, 6035157, 4371666),
    (6076347, 1045307, 3911974),
    (-1233152, -3946902, -2890807),
    (-644653, 5790212, 4797555),
    (6283590, 832662, 3599362),
    (-710945, -3968585, -3019308),
    (5847366, 1250553, 4212809),
    (46484, 5489839, 5145228),
    (5326784, 1631959, 4778506),
    (-5059677, 556253, 1470250),
    (5054516, -4637852, 1625822),
    (-557103, -3197101, -4777814),
    (4721863, -4930033, 1702333),
    (5366763, -4323575, 1551609),
    (6990880, -1201373, 1095255),
    (6575379, -2480216, 1231776),
    (6879988, -1639135, 1135207),
    (5655868, -3990292, 1480360),
    (-1361803, 787102, 5475364),
    (5922332, -3637855, 1412316),
    (6383078, -2881276, 1287597),
    (-4973609, -169500, 1654608),
    (1393349, 4728831, 5625995),
    (2722315, 3869170, 5738638),
    (3059426, 3658468, 5692869),
    (4585800, 2468403, 5218367),
    (2377307, 4071314, 5766018),
    (4013133, 2975427, 5451196),
    (4306697, 2727406, 5341130),
    (729367, 5136347, 5419068),
    (6165076, -3267684, 1347917),
    (3706384, 3212673, 5547532),
    (3387943, 3439955, 5628670),
    (4849247, 2198550, 5083769),
    (2280433, -6148339, 2210757),
    (5096072, 1918527, 4937827),
    (4822959, -202321, 5346937),
    (4407625, -1159601, 5478460),
    (2463546, -2676064, 5858390),
    (-4667809, 6154717, 434095),
    (1697581, -6269214, 2310981),
    (-4706173, -1645448, 1037287),
    (-5248039, 5654311, -1197434),
    (-4888113, 6023719, -77401),
    (-5461976, 5098012, -2473884),
    (1091955, -6346521, 2382607),
    (7073115, -753718, 1061418),
    (-5492418, 4716760, -3192346),
    (3653796, -2033156, 5651552),
    (-5159322, -779940, -661843),
    (-4444136, 1102586, 2726187),
    (-3338734, -153532, 4118368),
    (-3644622, -3380477, 256952),
    (-4157926, -1703712, 2323972),
    (2024215, 4262205, 5776817),
    (342048, -3235211, -4279907),
    (-4148939, -2683751, -2134441),
    (-2021707, -4668827, -229976),
    (-2019178, 6220029, 3864273),
    (7110828, 53213, 1006968),
    (5122625, 723911, 5111691),
    (-3761941, -630818, 3591196),
    (-4811750, -1105153, 1476353),
    (-1856459, -3722901, -3009174),
    (6741241, -2065798, 1180850),
    (-4502417, -2346098, -781581),
    (-4435352, -2334383, 170259),
    (1714047, 4503475, 5707495),
    (-5376584, 5404661, -1812939),
    (-3745765, -3212060, 1229844),
]
SIMPLICES = [
    (0, 1, 6),
    (1, 6, 13),
    (0, 33, 102),
    (0, 6, 33),
    (2, 6, 90),
    (2, 6, 13),
    (0, 1, 99),
    (0, 54, 88),
    (0, 37, 54),
    (0, 53, 56),
    (0, 25, 36),
    (0, 89, 102),
    (8, 94, 104),
    (4, 8, 94),
    (8, 9, 10),
    (0, 9, 106),
    (95, 99, 108),
    (10, 95, 108),
    (10, 95, 99),
    (54, 83, 88),
    (0, 36, 55),
    (0, 53, 55),
    (0, 25, 98),
    (25, 35, 98),
    (0, 37, 98),
    (35, 37, 98),
    (5, 6, 72),
    (6, 39, 72),
    (0, 57, 89),
    (0, 56, 60),
    (0, 63, 73),
    (6, 87, 90),
    (6, 87, 111),
    (6, 24, 85),
    (6, 85, 111),
    (6, 14, 82),
    (6, 24, 86),
    (6, 82, 86),
    (5, 6, 50),
    (6, 30, 43),
    (4, 30, 43),
    (6, 20, 22),
    (3, 6, 22),
    (3, 4, 22),
    (7, 8, 104),
    (7, 8, 10),
    (7, 64, 104),
    (7, 64, 105),
    (10, 11, 99),
    (9, 11, 99),
    (9, 10, 11),
    (37, 54, 77),
    (54, 77, 83),
    (36, 55, 91),
    (25, 36, 91),
    (25, 35, 91),
    (53, 55, 91),
    (53, 56, 91),
    (39, 61, 72),
    (5, 61, 72),
    (4, 8, 61),
    (5, 50, 61),
    (4, 43, 61),
    (31, 57, 59),
    (0, 59, 107),
    (0, 57, 59),
    (27, 31, 57),
    (27, 57, 89),
    (27, 31, 102),
    (27, 89, 102),
    (0, 58, 107),
    (0, 58, 63),
    (6, 15, 17),
    (6, 14, 15),
    (6, 32, 46),
    (6, 32, 50),
    (32, 46, 61),
    (32, 50, 61),
    (6, 38, 46),
    (6, 38, 43),
    (38, 46, 61),
    (38, 43, 61),
    (6, 17, 19),
    (6, 19, 20),
    (4, 22, 28),
    (20, 22, 28),
    (6, 30, 101),
    (3, 6, 101),
    (4, 30, 101),
    (3, 4, 101),
    (7, 10, 12),
    (10, 12, 84),
    (12, 84, 105),
    (10, 108, 112),
    (10, 84, 112),
    (87, 90, 92),
    (2, 90, 92),
    (84, 92, 108),
    (84, 92, 105),
    (64, 92, 105),
    (2, 13, 92),
    (1, 13, 92),
    (1, 92, 99),
    (92, 99, 108),
    (52, 85, 111),
    (52, 87, 111),
    (24, 52, 85),
    (52, 87, 92),
    (52, 64, 92),
    (24, 52, 86),
    (52, 82, 86),
    (0, 48, 88),
    (21, 48, 88),
    (0, 21, 48),
    (0, 9, 45),
    (0, 21, 45),
    (9, 21, 45),
    (9, 23, 106),
    (9, 23, 99),
    (0, 34, 99),
    (0, 16, 34),
    (16, 34, 99),
    (56, 60, 80),
    (56, 80, 91),
    (63, 73, 80),
    (35, 37, 81),
    (35, 81, 91),
    (37, 77, 81),
    (77, 81, 83),
    (81, 83, 88),
    (21, 81, 88),
    (9, 21, 81),
    (8, 9, 81),
    (8, 61, 81),
    (7, 96, 105),
    (12, 96, 105),
    (7, 12, 96),
    (84, 108, 109),
    (108, 109, 112),
    (14, 82, 93),
    (52, 82, 93),
    (14, 15, 93),
    (15, 17, 93),
    (17, 19, 93),
    (93, 94, 104),
    (19, 20, 93),
    (64, 93, 104),
    (52, 64, 93),
    (4, 93, 94),
    (4, 28, 93),
    (20, 28, 93),
    (23, 100, 106),
    (0, 100, 106),
    (0, 16, 100),
    (16, 99, 100),
    (23, 99, 100),
    (6, 49, 76),
    (62, 73, 80),
    (60, 62, 80),
    (0, 62, 73),
    (0, 60, 62),
    (18, 63, 80),
    (6, 18, 33),
    (40, 84, 112),
    (40, 84, 109),
    (40, 109, 112),
    (42, 58, 63),
    (18, 42, 63),
    (42, 58, 107),
    (18, 33, 42),
    (6, 44, 49),
    (44, 49, 103),
    (6, 39, 65),
    (39, 61, 65),
    (29, 42, 107),
    (29, 31, 59),
    (29, 59, 107),
    (29, 33, 42),
    (29, 31, 102),
    (29, 33, 102),
    (44, 79, 103),
    (18, 79, 80),
    (61, 81, 97),
    (76, 78, 103),
    (51, 78, 103),
    (41, 49, 103),
    (41, 51, 103),
    (41, 51, 78),
    (41, 49, 76),
    (41, 76, 78),
    (75, 80, 91),
    (75, 79, 80),
    (74, 75, 79),
    (6, 74, 75),
    (68, 76, 103),
    (6, 68, 76),
    (18, 26, 79),
    (6, 18, 26),
    (61, 65, 110),
    (61, 97, 110),
    (65, 66, 110),
    (67, 75, 91),
    (67, 81, 91),
    (66, 67, 81),
    (6, 67, 75),
    (6, 65, 67),
    (65, 66, 67),
    (70, 74, 79),
    (6, 70, 74),
    (44, 47, 79),
    (26, 47, 79),
    (6, 44, 47),
    (6, 26, 47),
    (66, 69, 110),
    (69, 97, 110),
    (66, 69, 81),
    (69, 81, 97),
    (70, 71, 79),
    (71, 79, 103),
    (68, 71, 103),
    (6, 68, 71),
    (6, 70, 71),
]


def _check(cond, msg):
    if not cond:
        raise ValueError(msg)


def _dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross3(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _det3(a, b, c):
    return _dot3(a, _cross3(b, c))


def _solve3_int_rhs(b0, b1, b2, den):
    """Exact solution of b_r . x = den (r = 0, 1, 2) as reduced integers (X, Y, Z, W), W > 0."""
    D = _det3(b0, b1, b2)
    _check(D != 0, "Singular 3x3 vertex system")
    c01 = _cross3(b0, b1)
    c12 = _cross3(b1, b2)
    c20 = _cross3(b2, b0)
    X = den * (c12[0] + c20[0] + c01[0])
    Y = den * (c12[1] + c20[1] + c01[1])
    Z = den * (c12[2] + c20[2] + c01[2])
    W = D
    if W < 0:
        X, Y, Z, W = -X, -Y, -Z, -W
    g = gcd(gcd(abs(X), abs(Y)), gcd(abs(Z), W))
    return (X // g, Y // g, Z // g, W // g)


def verify_mono_monostatic_exact(B_NUM, B_DEN, BOUND_IDX, SIMPLICES, verbose=False, exhaustive=False):
    F = len(B_NUM)
    _check(F >= 4 and B_DEN > 0, "Invalid F or B_DEN")
    _check(len(BOUND_IDX) == 4 and len(set(BOUND_IDX)) == 4, "Invalid BOUND_IDX")
    for idx in BOUND_IDX:
        _check(0 <= idx < F, "BOUND_IDX out of range")
    for row in B_NUM:
        _check(len(row) == 3, "Plane row is not a triple")
        for x in row:
            _check(type(x) is int, "Non-integer plane coefficient")
    _check(type(B_DEN) is int, "Non-integer B_DEN")

    # 1. Compactness: 0 is interior (0 < 1 on every plane) and b0 + l1 b1 + l2 b2 + l3 b3 = 0 with
    #    l1, l2, l3 > 0 and b1, b2, b3 independent, so the four half-spaces alone are bounded.
    b0, b1, b2, b3 = [B_NUM[i] for i in BOUND_IDX]
    D_b = _det3(b1, b2, b3)
    _check(D_b != 0, "Boundedness certificate planes do not span R^3")
    neg_b0 = (-b0[0], -b0[1], -b0[2])
    n1 = _det3(neg_b0, b2, b3)
    n2 = _det3(b1, neg_b0, b3)
    n3 = _det3(b1, b2, neg_b0)
    if D_b < 0:
        D_b, n1, n2, n3 = -D_b, -n1, -n2, -n3
    _check(n1 > 0 and n2 > 0 and n3 > 0, "Positive linear dependence failed")
    for q in range(3):
        _check(D_b * b0[q] + n1 * b1[q] + n2 * b2[q] + n3 * b3[q] == 0, "Dependence identity failed")

    # 2. Every listed triple is a simple vertex of P: three planes tight, all others strict.
    V = len(SIMPLICES)
    _check(V >= 4, "Too few vertices")
    verts = []
    seen_triples = set()
    pair_to_verts = {}
    face_to_verts = [[] for _ in range(F)]
    for k, triple in enumerate(SIMPLICES):
        _check(len(triple) == 3, "Non-triple simplex entry")
        i0, i1, i2 = sorted(triple)
        _check(0 <= i0 < i1 < i2 < F, "Plane index out of range")
        key = (i0, i1, i2)
        _check(key not in seen_triples, "Duplicate vertex triple %r" % (key,))
        seen_triples.add(key)
        X, Y, Z, W = _solve3_int_rhs(B_NUM[i0], B_NUM[i1], B_NUM[i2], B_DEN)
        rhs = B_DEN * W
        for j in range(F):
            bj = B_NUM[j]
            lhs = bj[0] * X + bj[1] * Y + bj[2] * Z
            if j == i0 or j == i1 or j == i2:
                _check(lhs == rhs, "Vertex %d failed exact incidence on face %d" % (k, j))
            else:
                _check(lhs < rhs, "Vertex %d violated strict inequality on face %d" % (k, j))
        verts.append((X, Y, Z, W))
        for ia, ib in ((i0, i1), (i1, i2), (i0, i2)):
            pair_to_verts.setdefault((ia, ib), []).append(k)
        face_to_verts[i0].append(k)
        face_to_verts[i1].append(k)
        face_to_verts[i2].append(k)

    #    Each plane pair met at a vertex carries exactly two listed vertices: the two ends of that
    #    edge of P.  So every neighbour of a listed vertex is listed; the graph of P is connected,
    #    hence the list is the full vertex set (Balinski).
    edges = []
    v_adj = [[] for _ in range(V)]
    for (fa, fb), ks in pair_to_verts.items():
        _check(len(ks) == 2, "Plane pair %r does not have exactly 2 vertices" % ((fa, fb),))
        k1, k2 = ks[0], ks[1]
        _check(k1 != k2, "Self-loop edge")
        edges.append((k1, k2, fa, fb))
        v_adj[k1].append(k2)
        v_adj[k2].append(k1)
    E = len(edges)
    _check(2 * E == 3 * V, "1-skeleton not 3-regular")
    _check(V - E + F == 2, "Euler formula failed: V=%d, E=%d, F=%d" % (V, E, F))
    visited = [False] * V
    stack = [0]
    visited[0] = True
    cnt = 0
    while stack:
        cur = stack.pop()
        cnt += 1
        for nb in v_adj[cur]:
            if not visited[nb]:
                visited[nb] = True
                stack.append(nb)
    _check(cnt == V, "1-skeleton disconnected: %d != %d" % (cnt, V))
    for i in range(F):
        _check(len(face_to_verts[i]) >= 3, "Face %d has fewer than 3 vertices" % i)

    # 3. Outward convex face cycles, closed oriented surface, exact volume and centroid.
    #    v_k = X_k / W_k.  PI = product of all W_k.  With fan triangles (a, b, c) of each face:
    #      6 vol  = sum det(X_a, X_b, X_c) / (W_a W_b W_c)                          = S6 / PI
    #      24 M   = sum det(...) (X_a W_b W_c + X_b W_a W_c + X_c W_a W_b) / (W_a W_b W_c)^2 = T / PI^2
    #      G = M / vol = T / (4 S6 PI)
    face_adj = [{} for _ in range(F)]
    face_nb = [[] for _ in range(F)]
    for k1, k2, fa, fb in edges:
        face_adj[fa].setdefault(k1, []).append(k2)
        face_adj[fa].setdefault(k2, []).append(k1)
        face_adj[fb].setdefault(k1, []).append(k2)
        face_adj[fb].setdefault(k2, []).append(k1)
        face_nb[fa].append(fb)
        face_nb[fb].append(fa)
    PI = 1
    for X, Y, Z, W in verts:
        _check(W > 0, "Non-positive vertex denominator")
        PI *= W
    PI2 = PI * PI
    dir_edge_owner = {}
    S6 = 0
    T0 = 0
    T1 = 0
    T2 = 0
    for i in range(F):
        f_verts = face_to_verts[i]
        adj_i = face_adj[i]
        for k in f_verts:
            _check(len(adj_i[k]) == 2, "Face %d vertex %d degree != 2" % (i, k))
        cycle = [f_verts[0], adj_i[f_verts[0]][0]]
        while True:
            _check(len(cycle) <= len(f_verts), "Face %d boundary is not a single cycle" % i)
            prev_v, cur_v = cycle[-2], cycle[-1]
            nbs = adj_i[cur_v]
            nxt = nbs[0] if nbs[1] == prev_v else nbs[1]
            if nxt == cycle[0]:
                break
            cycle.append(nxt)
        _check(len(cycle) == len(f_verts), "Face %d cycle incomplete" % i)
        bi = B_NUM[i]
        Xa = verts[cycle[0]]
        Wa = Xa[3]

        def _turn(kb, kc):
            # sign of ((v_b - v_a) x (v_c - v_a)) . b_i ; all denominators are positive
            Xb = verts[kb]
            Xc = verts[kc]
            eb = (Wa * Xb[0] - Xb[3] * Xa[0], Wa * Xb[1] - Xb[3] * Xa[1], Wa * Xb[2] - Xb[3] * Xa[2])
            ec = (Wa * Xc[0] - Xc[3] * Xa[0], Wa * Xc[1] - Xc[3] * Xa[1], Wa * Xc[2] - Xc[3] * Xa[2])
            return _dot3(_cross3(eb, ec), bi)

        sgn = _turn(cycle[1], cycle[2])
        _check(sgn != 0, "Collinear vertices on face %d" % i)
        if sgn < 0:
            cycle.reverse()
            Xa = verts[cycle[0]]
            Wa = Xa[3]
        m = len(cycle)
        for t in range(m):
            de = (cycle[t], cycle[(t + 1) % m])
            _check(de not in dir_edge_owner, "Duplicate directed edge %r" % (de,))
            dir_edge_owner[de] = i
        for t in range(1, m - 1):
            Xb = verts[cycle[t]]
            Xc = verts[cycle[t + 1]]
            _check(_turn(cycle[t], cycle[t + 1]) > 0, "Non-convex turn on face %d" % i)
            d = _det3(Xa, Xb, Xc)
            _check(d > 0, "Non-positive tetrahedron volume on face %d" % i)
            Wb = Xb[3]
            Wc = Xc[3]
            wabc = Wa * Wb * Wc
            S6 += d * (PI // wabc)
            c2 = d * (PI2 // (wabc * wabc))
            wbc = Wb * Wc
            wac = Wa * Wc
            wab = Wa * Wb
            T0 += c2 * (Xa[0] * wbc + Xb[0] * wac + Xc[0] * wab)
            T1 += c2 * (Xa[1] * wbc + Xb[1] * wac + Xc[1] * wab)
            T2 += c2 * (Xa[2] * wbc + Xb[2] * wac + Xc[2] * wab)
    _check(len(dir_edge_owner) == 2 * E, "Directed edge count mismatch")
    for (u, w), fi in dir_edge_owner.items():
        _check((w, u) in dir_edge_owner and dir_edge_owner[(w, u)] != fi, "Open or non-manifold edge")
    _check(S6 > 0, "Non-positive total volume")
    GW = 4 * S6 * PI
    g = gcd(gcd(GW, abs(T0)), gcd(abs(T1), abs(T2)))
    GW //= g
    GX = T0 // g
    GY = T1 // g
    GZ = T2 // g
    GV = (GX, GY, GZ)

    # 4. Centred quantities.
    #    Face i about G: a_i = GW b_i / Dn_i,  Dn_i = B_DEN GW - b_i . GV > 0  (G strictly inside).
    #    Vertex k about G: u_k = P_k / (GW W_k),  P_k = GW X_k - W_k GV.
    Dn = []
    Bsq = []
    for i in range(F):
        bi = B_NUM[i]
        Di = B_DEN * GW - _dot3(bi, GV)
        _check(Di > 0, "Centroid G not strictly inside face %d" % i)
        Dn.append(Di)
        Bsq.append(_dot3(bi, bi))
        _check(Bsq[-1] > 0, "Zero face normal %d" % i)
    Pv = []
    for X, Y, Z, W in verts:
        p = (GW * X - W * GX, GW * Y - W * GY, GW * Z - W * GZ)
        _check(p[0] != 0 or p[1] != 0 or p[2] != 0, "Vertex coincides with centroid G")
        Pv.append(p)

    def face_sign(i, j):
        # sign of a_i . (a_j - a_i):  > 0 means the foot of G on plane i violates half-space j
        return Dn[i] * _dot3(B_NUM[i], B_NUM[j]) - Dn[j] * Bsq[i]

    def vert_sign(k, l):
        # sign of u_k . (u_l - u_k) = sign of (v_k - G) . (v_l - v_k)
        Xk = verts[k]
        Xl = verts[l]
        Wk = Xk[3]
        Wl = Xl[3]
        return _dot3(Pv[k], (Wk * Xl[0] - Wl * Xk[0], Wk * Xl[1] - Wl * Xk[1], Wk * Xl[2] - Wl * Xk[2]))

    # 5a. Faces.  Face i is a (possibly degenerate) equilibrium iff no j has sign > 0.
    stable_faces = []
    for i in range(F):
        has_pos = False
        if not exhaustive:
            for j in face_nb[i]:
                if face_sign(i, j) > 0:
                    has_pos = True
                    break
        if not has_pos:
            has_zero = False
            for j in range(F):
                if j == i:
                    continue
                s = face_sign(i, j)
                if s > 0:
                    has_pos = True
                    if not exhaustive:
                        break
                elif s == 0:
                    has_zero = True
            if not has_pos:
                _check(not has_zero, "Degenerate boundary equilibrium on face %d" % i)
                stable_faces.append(i)

    # 5b. Vertices.  Vertex k is a (possibly degenerate) equilibrium iff no l has sign > 0.
    unstable_verts = []
    for k in range(V):
        has_pos = False
        if not exhaustive:
            for l in v_adj[k]:
                if vert_sign(k, l) > 0:
                    has_pos = True
                    break
        if not has_pos:
            has_zero = False
            for l in range(V):
                if l == k:
                    continue
                s = vert_sign(k, l)
                if s > 0:
                    has_pos = True
                    if not exhaustive:
                        break
                elif s == 0:
                    has_zero = True
            if not has_pos:
                _check(not has_zero, "Degenerate boundary equilibrium on vertex %d" % k)
                unstable_verts.append(k)

    # 5c. Edges.  Edge (k1, k2) between faces (fa, fb) is no equilibrium, not even a degenerate
    #     one, iff at least one of the four signs is strictly positive.
    for k1, k2, fa, fb in edges:
        _check(vert_sign(k1, k2) != 0 and vert_sign(k2, k1) != 0,
               "Centroid projection is at an edge endpoint")
        _check(face_sign(fa, fb) != 0 and face_sign(fb, fa) != 0,
               "Centroid face projection is on a facet boundary line")
    saddle_edges = 0
    for k1, k2, fa, fb in edges:
        if vert_sign(k1, k2) > 0 or vert_sign(k2, k1) > 0 or face_sign(fa, fb) > 0 or face_sign(fb, fa) > 0:
            continue
        saddle_edges += 1

    _check(len(stable_faces) == 1, "Expected S=1, got S=%d" % len(stable_faces))
    _check(saddle_edges == 0, "Expected H=0, got H=%d" % saddle_edges)
    _check(len(unstable_verts) == 1, "Expected U=1, got U=%d" % len(unstable_verts))
    if verbose:
        print(
            "[EXACT PURE-INT VERIFY] F=%d, V=%d, E=%d (V-E+F=%d) | S=1 (face %d), H=0, U=1 (vertex %d) | PASS"
            % (F, V, E, V - E + F, stable_faces[0], unstable_verts[0]),
            file=sys.stderr,
            flush=True,
        )
    return {
        "F": F, "V": V, "E": E,
        "S": 1, "H": 0, "U": 1,
        "stable_face": stable_faces[0],
        "unstable_vertex": unstable_verts[0],
    }

# Lower-bound certificate from PR #243436.
import base64
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
import lzma
import sys


def check(cond, msg="Verification check failed"):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Exact Fraction-Free Bareiss Sylvester Positive-Definiteness Verifier
# ---------------------------------------------------------------------------

def is_strictly_pd_int(W):
    """Return True iff symmetric integer matrix W is strictly positive definite,
    verified via exact fraction-free Bareiss leading principal minor determinants.
    """
    n = len(W)
    check(n >= 1, "Empty matrix in Bareiss check")
    for r in range(n):
        check(len(W[r]) == n, "Non-square matrix in Bareiss check")
        for c in range(r + 1, n):
            check(isinstance(W[r][c], int) and W[r][c] == W[c][r], "Matrix not integer symmetric")
        check(isinstance(W[r][r], int), "Diagonal entry not int")

    M = [row[:] for row in W]
    prev = 1
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            Mik = M[i][k]
            row_i = M[i]
            row_k = M[k]
            for j in range(k + 1, n):
                num = row_i[j] * piv - Mik * row_k[j]
                check(num % prev == 0, "Bareiss exact division invariant violated")
                row_i[j] = num // prev
        prev = piv
    return True


# ---------------------------------------------------------------------------
# Stage 1: Lower Bound V_U >= 9 (Refutation of All 196 Blocker Trees, n = 4..8)
# ---------------------------------------------------------------------------

CHAIN_CERTS = {2: (126, 1, (500, 1997)), 3: (251, 1, (501, 999, 1998)), 4: (347, 1, (530, 809, 1236, 1888)), 5: (423, 1, (564, 751, 1000, 1333, 1777)), 6: (483, 1, (595, 732, 901, 1110, 1367, 1684)), 7: (532, 1, (624, 730, 854, 1000, 1172, 1372, 1608))}

CERT_STREAM_B85 = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;DwM$W?cXPZWu|K53#?dRv0k7JMr@K@+&vnlCz92TA~{-_~JTP+y5>+rL<}tk<0L=+!fst"
    "tJneEAne?q?aQu3-DkD}d#*BO7)5rS0i8*0XY>lr7<V^Ye!OdTZ@et^<aS5Jcu|#N26!)PL3Ig;1RMkd@@1~gfpnpwuuXYX{4jH5"
    "`EhWyFg!CWE@|7(mkO6y*Y{uWxZH-l#X`x4A{`w2=|kjDuo|0wJ5Ks#G^MF^Pi=T-zb!vF&~p#O>|yA!__sz29AUgJ36QNu8mRW%"
    "@j24{<VTg<z8mN1pB!)A@}4ASBCX?OOkglO6CPEp$nECPC^49HFB`X7&{po9MN?=~_~Ye1fI4eCMAgt{vy>5+&U*<Pae#YjJqFrz"
    "ON3t~CY2hd3t+3iAec9dy)@_7%b`0f&vY@2VSwbr2O+PXB$=h$FG*;0U1KJ|3(a*oa>hBe?L<#h#%LC<vx((K^EOCK+ovsR^$F^{"
    "I{lo}(^jYc9yTQYkgJ%z{KkDBu$J6PXKV_jDhUL2+ofHkK$lL8{!I`l?n#wSc)!=wPcqus?)sGhv+Q<=3ArY8s1^rI+>BR)+lmDH"
    "YY4MrZxH}b`4Vi22<DkF<A0_^@@sn76Wokh$oP!@ptRrkOA6t;cHjbGuJL2wSod1rQkPXxx{T#fgJ?(VyjJ1`#SG%1MW#3j(A`*S"
    "()lw1VOckdQ$FrlAsla`t)-DuO=jHVr8A5@@Y-QpT%02KEv8#bS}Lu_S^#wYD81l)L8E0;L@U|xL)(V+nawVvD;Q=EEU@*>2*C)>"
    "<oMyabl`hvC!4f`s_=pXXK&d%pi33Xl9B;4_xUcA>z$|4TJY?O!0AiBothA(nU3gy%Wu6dd&aEHLtpai>PY%>tfD^Rj0#iiM#klr"
    "q2hvnZbO}D9nZP=E{kwBnWrLIL;(<Zu-pt}e`Scc)zx-6x>CdSlGL7S>ZL^@XrG=xkHhZh)IF8kngGH>RB}ddTv7p_opx%|{>vZ|"
    "+>PaOH+2gAoZ%<L7*CIws$S9L_4dyqNk!d;A*qKIVhRxBM%S4DnG)x+jX}V@fF?3_`-U}ZQ399C*D@2eNy{B(ggU5KNRI*5xl*<e"
    "_0ez?#n@C9m~G~uleC3CG+9S02tmMk=Kfp%cR}dpkj{p+RDJVktNQj?<1*!u6|O}A$?kc}nzIR1-gF1cH*_htCd<S;EeR{9!mxjt"
    ")hG`#D*sD2SNuiBC!;-g+KsHrdjWppS8oRekQHEGL^+(-td~Ux5OeDalnl0URC|VE!^BUr%L7!k+J*pKovLBt389)2;m~3h2XzGM"
    "U!4@tprKR)YMzMw3I$|NoQ52^gM^Kjkf~Z&lqz^p;KT`%!<B&3uG$4Z+87#ghUYT|fk?fteDFzhQNa%ksQx@P8mE@BoO7lVFC|<g"
    "C8)p>r<!m7B-gjHL7e^cAL%<{c#&~_-j}B7R_}I^uFF?*^u^?dD0h`p1v)Uscmfb$nmZzST1~oT5v7Rm^BAiZ0uUNGLGX-0@Qb()"
    "JJ3zJuIsG!r^w|TAn0~qcV*UU5YBEXvz*Hfw~;cG*Jc}uq0apZG0p!O+9LI6_m{`9wK%A1(h?<afqm~@bbdj$Jq@Kpj2_p7sMqe7"
    "!=4Ux#X&*_5fXK|VD0LbitVw)8*f-5sUs!0P2o;`#QEXCaalYxq2M-onVYMPi;2^s)&>$WHyPV2R;3=X%Uj#)ST_OUH|8a}s2B`x"
    "t4;}@%O5|6|4*FQN2DHhsrOcg6CI~=WyKhU@Dw!_pFF%hZ4J#<4vNIk&BBlLc*cYNR!9wMDu_gGAn4&s+_mD`k;F}Qfo&=WtzfqR"
    "Nc6EdlwkMU7N1gZ%@-bTa*_J%K5XF1FU}oqURcc_$mmurT{g>NmHL>-YITjX5cFF$MB6Y!(8+Pea)$c02#)@)xF57*s#N$~^ZKId"
    "ZfEl|qVCjZ({_ehstbKYmh<ebGI-(8T4hV1tYlrNj=4lT*xEMooo1})r8!Z%Ey<a<x<1^#XK}j}s?uqLnCvCW!oEZRa}ItNnHhsB"
    "OW-Zh6FWYK!tI;F_wk(08VitPD7XCCdFE5{q!+b0e@=h^=}nkG2zz1R!frZ+8yQ1otd4_>o|Vt4#KCb!fA#m7ICJ?E=)0nxDgUh7"
    "<Tj)n^4lR>`4Cza1?)mP3KY^W>O=s_HdCb=N0I6%d+V62j1gPj?dVgc)}*v4#?*YjG9m^N+9qto8nEkbai<&SO96fIa>O;~UI;@h"
    ";hjKfcadCe(aeuWJLohO0U*gv0XlZA_q>(Ik1>o~2lk1Ff0I#Zo>c{_y*2^iP`nn8^b3-m)&$%{q`;zYC&S_0fmta`88?CMIen$O"
    "$Qql*aSIj3d72wazjR4M83-IXC)fj$Qz4De!d?A@5~fUh7kKtec@<-_&keVKhD<eq;+|?E539P@Ot%WnsKbb;`E%u*q@KQre>3%r"
    "VSWbLZH<uan9qw9g9$yMI%#}1OFA_FmnZ72og6rq&W#zDYZ+S#$h>)2rT#!t42+%g1t9Xp!Fb<zUom69+JSwgm48fRIK~lE0RKtC"
    ";Dyrvn`c^O^Fr`nDl*h9%{e>@j^Pai@f)ci7B~xUXpke#kJ|TDwi(Tud=h_Cf=Og1h<r@bZ1x{KA(t_F!AZwgb%Q0A1;LT$&BAg0"
    "^9|Q%J^&1D)O#n?!8WmYW)5d<81(W8KUD_?l;p>OH5Fw<J5FH+z)UwW0PI*)jM@A^0=_3XJ|~kc*4##e*0yu}O=RAAO6!^Lv(5pf"
    "YUq}#RR@gr_w(lP=kWk0TL`CdSQ2cA_i}cCD*PjC?1}O`*GVc};C>9~D_J*4k*;mf@0A3>6Ee{5{~*B4Us2On#;%bDuvoxqoqT27"
    "PUEy2^UTb)(oUJv;z`SCqd!_rI8Xpe;d+268(TxvDp#7T)u6SaQ#2d<ew~9V!rc=8X(&x^G4uHrpM?`i(Fbfld%CLfnp!b|XnawF"
    "reJ}tb+Rm<M3OF}EdJ1e-xgM4gZJ%@@ds>&Da9{e7Fe+W(%8MF{5I%VJmY+OGTdlUTEJ$9fTpgDi%wQ1eaNo7r+4c)dKsOZN}+UA"
    "AWWQ5xk+K+eww2=)P0|>8$kU5(i)B=S0{fXbRPLS%?}3dKGmOn({#q+G6%?JKC%Bnm9(V|1H+kIE|C6Fm7E|@t``DGaVjmvj5nbk"
    "llxY2u+;>SJ<gxX+K28|!mvoDucJp~{`;aFVwwy_;ie!zH~01%N5^y1VHS9g?x@5@k9z6$EgYvz|92Rq9Zv-}Xz!oC@meaS{2hZk"
    "j@XXDLf)yVH5&Bz3etN%)dG-g4*5F_+@J=^NE4UaTg>ShpW%N#MIm__Y3g(BV~s$a`z}SttLSvar@+;qKzJEXRd7wB(VbIkl$voI"
    "b4O8yP-z>=wO(Y5v6=lHNBO>s>|?H(m%GqroM6phaspny$UBa;7#I_Yts~JjD5i{EXu3Z=hVwvdMg49fMI#{2kf_!=4=;5k`a_Gh"
    "i}SuSB|ZOcY1fXU`~ZgLKqA)@k=BAI#0tD^?i@#%k>4M)@C7J?cY@)th;OJ6G?c@4ufR0v_AnJLM5g?&-5Ut?_rbDe3-hr|2-}^i"
    "?h9m)5GyFq)BxJ*pc$8R+o{Z^PghE66tqx-G<mz}rfgcCIdy(1vJ@=c;CO<*x4~^#Yc2m`s!rei_6G^GlRifdNDWsE-IN&h?fTp#"
    "dPrzVsRc1$J+c7nHOVu@HJuIYW1+GoM?S}Vg23|>R55~bN#|I@PWfmNnfy%i8aX#DU1#&Q>4JO4fybPoG+ReBXh(!HMy<=~i_&DG"
    "?g<Y-nh#nwX^?!xq2qiViS3_4Hs$m2$hD__uPWpgWf~5tQtC}%dx5*LuJmh_KMXjJ4y&U|dMMc>Fr4YK(=0u`mVgF?g`ChNb^*CB"
    "B0gE|pc4n1tl>x54Z_8<&T%vRns5pb+ao<)7Ks^B-OWY+HM_m<BdQ&wYk((ltiWYemMoTV%R^ui_1d40bk}PPqa&4JUR!0YtAub0"
    "6(LlLQv8Wciwa7r{_=>nz9-UY^6E5YlL6{FR&5TYDq{d?MNr(`evD+_>Z4@%%4{^)AH4)B_;gqq68BD^4Lmfi0Pf>fil>A5>#R7("
    "5|Z<>CIJ(QAUU041BiAIs&JV11+A4I1kp#gJrkci6t?0vG?z*$ve&*)uEv{Oy9Ho)BpT}npfU2GeyLhu%j3k-TCFF3>IdD<X7^U^"
    "CE^r|WhuP!)6B_<yNHMtXSs;DaYqOtpawo(QlPs^O&iX{ebI!sH@nBk!LysEIr1S_rO-jI@IN-SpR^D_P9BmKu6VmJ=l2-hhbq`5"
    "`<wL37o43<-0MvR-zxPADg!OF;It0*`Zae{?^oT&0r^-HYVE2H3uD#pMHz_5FM74Jpfzq$-nKeMHvjnXD{{4&z#9S-ur=wiR?L_E"
    "x)^fZr%U=WuQY+896jQp;_zxOPLR%_q_L6ZMUg-Pe6RP#uDfk8v%$wZ$S+gd4sdit+IN|<4Q|cw&Oo+zP*t@aFnl~GT!|~+pq+U5"
    "<n6?5m}rfbfh>iAck|&Qbp%OTK6ZZ8ts&UGSR9+``InF1O}XqR!}h3T1aBx&6G?|Ngm}&?%~q-FcjR6`;TRej369kV;k&;`M5Gt2"
    "<)%7cUyIPAS?7|_zw<#=Qm#%k(@71d((0la!~f8f)d#pjCkmX4u%Z4pQ5Z7DIwBNJ)hpO=uT`+n&NXH|mNrG@j|wFVOfkJ6ulsK&"
    "oguqRn|g4)&05fe>U+mjR7)eMLLdW2tR^&zQ^Nq}{!Ck)q*L3umkD$?y=8;5`sYP+939<n)!Txfp?haAmo6AV@G8e-{$pjGxQc5o"
    "i1>Mvzcao*Nb17&^0HkpAWlYkP7DRh5^Fw$daCl|bQDgzv=zV<(KwJNHwyYvZ2IXyDkloeq|yWqe2PT(sgHuGVu{9<pF~hYf+>hS"
    "NwCBQ16Ld1XcIAN1iMRY%KG0Ww;i6S)|`%3=t+w&-q(nz&X)bN{5oyyO=#(yhmGM&({#Sxh_whbANB7A(Nqgar`<q8xS1PWq-Uz<"
    "ssxHL4w(<bkKcs2R0ULQ+KD^l=>D3613!vI=MovUCd?zMH>o)AO}D+2DlNzJErNRwpTzAr3)=)_{a~5IVn}etX5TNz77;TgT2u;S"
    "BS7n+`4Z}@D;o`i4sa&M^=BYh83IH5fdkA!8cnlEEyx`9E6uQmOPhqrN(P%mBgAxUOC;>ok&VHuQei4}y*gG-Zn50C2WP?yR!EjU"
    "&ghM0;V#@vm|X2i!;y8cRPj5`{7`r92f&`7f6Cdz;G#LMyJ|e6iDj1Dpm8Oy0P7J!N#$!YudS$<e&q-q|LyVFVBaJ%0s`$0rnt*I"
    "`wKJUOGmW{pHD1P%NDJ@GijD!mFu{tp-KseiU|ut*GLn73^M=^Jy{Ka%w>s~lh&X;x~a*eORT}M)DLI}&1etY=!siv9Q)sDmFt%y"
    "t7I7r*L%RrH5dvwo10;*G9t7989YR?>;4;U#Np728XD@)yz?!R5$MK!9B1O~@c~9Y5rD@xg^<sep6g;YWUQ2o!2iJZ5B8;VrdOc&"
    "YC3O==n2&Hq4iZgm#9vm)#>!<4;xZq8+`hN!nvw7X7u`!i(+FwV@Hz2<&nie^LZwsqPQIXJxFo%>t%xcF>2q;a<1olWLq6D99#s|"
    "RDJz{maMw`BWZ;6hP<K3G|;PV0auvfVvABmVQZ#yIRx(F${krEgPLPBG_C4@6DL}FzhwV#ho8FatzrJ^t^>*-CTEv^>pzvG35DAk"
    "a;6n?R5+2%?SgZk4Gjpf8@oDK>!B{o)T4jk&PY)s#e!(a{S7*XC%Ci;k`8FZH&$yTe255eHwp;;$AKD_A$6~=Fu|wu&SEHLN*ChW"
    "(^45Bxxvd_^e~6$lX{aAG>n1?l=4O1=Z-+XR@IxDcwK7gccTiI5~1sj4WG2%b+A$>L4k3+I%O4cEWS@;FH0wirB;7w(4?0`fQTh@"
    "CjDZXv>c!6wc<JY5%^Dr;lT2|0<!Pe^AUqhKN5i73S$t{P+uggAciaMogibDxc^Tcwb4WRv#Z61>-BsqTF&4gQ{+s-7LLdDiE@`1"
    "QN}>n(ZD@cB3npumMxzn(rn#4mpX?Fm!dQsoxxKR_1=w4CIkZ|Q?AG>azUv97GyE4(TnuhF<S}YqmuvdHzy?~o`cJZx#58P`0PNc"
    "pmXrx@s_#uFuS)CGFFufhc^DLF?oUQ%D4ujbBcHa!Jr~i+Wb2G0-T|B8fN(1!!S^~uhkR=c2(xd*O?1HF-r=~sS$DDmU?(7J=o0)"
    "YW{n;vWMm2`JJp2bm99Gx$2WTQTrD+_mxrtC{{3Zp$`4Ge=xe1h<;~QJv<!!nq=W{mwM)NRwQI|egM|jZxXu;sL}uH)1sS&<YZ4#"
    "&R^hf`OMn$w$sr%EB5UqZ-Z2_-U@!R^Gc;BzoJ}-qiDPuZoT*m(5W|{j&MtO4tcA3DLLiZ(?+nSicHP$_P6uVWy~{`|IHaoHU`cY"
    "@cYDTPdtjus}~1yRwv!q)Pm=nOM&jQLMY}*b4uF7D=1LWJ*a=#u8S|QA-!6bkF{ol5{452c!Xd7w)i#XKUh#1@$HEsH(*LxB0}cw"
    ";DN;X;Pto()>2W!P4cpk&$&0@J}L;4AMK1vaae773C1^qJ`;6=@t&#0xy0FE@vS&v^->LpSPTjXyI;c*x)G(hfkWYCGegQz_DPf?"
    "ESqz!n0;}w_vXOPqW1|JN62o1FAC9kmxBmLvAEY9kF&)5gJ`nhKD&N5eiUw&?J1pzqa$zjEd4l{>8G>Ru7EQLBkrUJrj{JrXqdTQ"
    "3vxmswKaN{O9v*;3QxOYL&CHq_b}lT&a9X+6Q2|Tw?6A5#IkZa=m?SK3QXo<mvFu!YoPPp4KkvUou&}+5}_n*rIwOQE1zk<g-QVD"
    "`V|cRtTSzo6vNF7Ajh;<?EL9on8v%L;?l^w+sR#Fog<S5JXDY~r0#q(uf08YGo&AT*+TI6re8A^otqjMU`cc@J;xb}tS9j>xU)$k"
    "`!C7_mDB69vgm-X5*?*zdCH+Dn|JPV_L4u6ca||C$H>-{6e;gyHu~SG*w0iAmUnLN%SPORoAKV=BtZDWz_7J9nlEVOYIYqwV2G8r"
    "A6T3&^U;flZSecXYt3)Mp9Dc{VAFo}a@ivfFLc2D0E!_j9!65DYeCd%F>X1b>+T*eQZ!t6Q-m0WRhZUvf9ieT&-vYDZ(#z~MI$i5"
    "U=fMmDMk}D-)w$uo9)uRthkTaFQ}CWj?JfIXlQzE2-HR<=DW#E3`1EoB+@cyi^UwzDs|HFc)iUW^GICFHMfe<o!^hEG4ZqbqaL9g"
    "Zo;P$A)+_SiIiw-AE0{WkH=)f6WfeyIK!~AVeN3a7$$_+sk0trC38SU@G$(ZLQ#lsE4l1!(pRlI+(>6yZz=CHQQhQCQn9|`7t#tv"
    "kmQh&lvb2MiaXgWL%<T}1Gw4>=(-67mT15~_a1kY22NYbGT5|iOR8y`g!F?j!U~SZnxXHVi%%^o2mScM($WZb@0@(vhQ|?A1XVNR"
    "yQ3*e*oE$Go+g5<axD>{Jcte!mF1U*>^YoZ@inW13ZYS{9??5^Q;Ex`j?xJ2<Y@RHyD*`nx;Ln#$`PV~OW?>A;Ny=khe3CZu6E=A"
    "FyMl$LT-z6sE=UM?;SwvS_47lX?nl2bruLy>yt0$v_I}M!uEl#0rdWY`Pp(pI0W0DSb;a0*Dir{VNXJnC$#sJ8aL6?Rdq!tgHmCS"
    "kp!%&ae*iwze+Fjs@RnDFQP4MEH$ZqITzbk9dni&zq1KKHF5TmdLJ8)jR^rRHG|6axpSfppB8AUMuC=LhY=57JL^5~%96PlRYs2("
    "p8hVZwXXwGI<yq&ID`RtYUkNm1`uKmBh$PoAa2z$&a!>J@uLbq<<e|>AKD<`H%)*)0LRtZ!paTbHEGWe6tSzMX&PhwkXyc*2D;8I"
    "As_Gdvy?$EN!vl`g8Nut!R!~KU#R4&@%P(Kk4UYN>j;v3e3~06y6-h-4z=DP1ORSI+5+99gow}>x9X?6gH^yslblf$)fFzOc^rV9"
    "Z|>L%^Wb;PLty)tBJ}J(x#uw+@XyYYMK(m*i)KQYqlNT2bisr+UzCL9dT*mj2*xJf#!n_#DF-u<(l53|?(;cW?29b)60HG=oRybo"
    "R`~B6sWB>*`V&t8r)84DjsfGlr#(eegi)dxL<cs{6=D(HMtiyjdemiJdg{WmfDQxhIt3h%?)jiQ+9;H4P%JL3hy-eK%2A^py911X"
    "rMj7N-koS3`iPmLR}rCi6}xf}MzR!`i)^N&uP&E7I74$lHp-qB0JZN5VenEG)r@C#0>IAgEuEju6*cudH0<N+yoC=%lg%ELL?t*O"
    "eJlGA=J|8fZ>WkpYP;gcU?OA2E1*Rk%3pAtBy3k3$?v-U5ua?Q{gBHp0|)jD6VGXeEMZVfY4s3LpW?KKTbYX+s<TKNJ~LQHOiJj|"
    "1VAq%ESq22UU6v}?!fnCx#mS*<lgjf00e%@W3xY0n{oX;<b<rBTkjF;!eayxD8?^2Mo~Cd%~grl?RvjMrORTr?ZhSd1JVVAUV7o<"
    "5Zu*eosXv@mBKj^dCtF(Ef^%A23}@%L5C@E$VolT%h_^p+y9}t-tJCOiT4c};P#wEu9HhJ4ZSu;bw!GwFdEdbL>Di>)zHM|rus<K"
    "M9*4WX$di<iZD4|iPsucLTJeJVuP8FvdE7c6?t5%VWx(tD6m8jHZzIEEw+PDiUGN_RNfpTAcT#ddK4yj2Pq2gP8~*V@iY_#1sm5!"
    "tH12FnL6cOij(;zw|I*s?R7@Qj;2904^jmRcT!p)x8<0@Oz(cSZmp&!p!;KFFYe!WM807o1fO}#oCI{7hA38$d_TA?CmM)1T)CEc"
    "s<20rmCI}0I25Y^(kVv)6Jb0arl19_k{VcFclvWT2}FySou^=fAmy4RV8bslIP}aN77Y>(HF3D24$ACJhPUl=&h50fQa^|MtTUZG"
    ">d<{^=|CaQ=V~VjHtNEfY?dLH9!)1;gadC~_h<{ofN=C{B=uo5Z@khw3-=pV8GQSpZ&U;U<Dt{DI*{Wr%u-jzD*h$9n-1NP6a0@I"
    "nP}a+ny<l+yq+?J_c2b#u~*4Uahfl})z6Of<cn#rgUPsCm`;WemH)e<h!MuhjHfSLk4~y4$@gJJqV?*7U+EBR+nkGFJTAA%D5!Hd"
    "k4B9y?W4KS=Hk~zDd9pYhG&*d62#1+O^1ELc`FMKaN(YdnS0Nl*%B(D4U*8hk=l#{{vNtxvf)cS+R2nOUoC6u*wf+v{1+c>(XWc`"
    "{{zd4R3}ss)PNqj$t@^)irLg0{0w_@>~>>GOm7xmC0pls-Pt;SJu{N3oI*jMDXFc8au_Sp()rKQMr=K!sLm>`S9(`Yu(ws82BiI="
    "Xc#LPM-roTV_xM2*<Xxc9RJYB|C^dJEgecElp+Q!k=8Hj%?EU>fn2wgX1s;FL@o%rWP~oU5ZlHYI;_(m22xihea6VqHXsn<DDbCQ"
    "i80O~c47>3ga?L~!h*L=eWM4v>b45p0gnTE(RE9@f?#%G;5&5xsxFICJgaRe4sS~-NOUgr@YGGX9{v&W3I%9NC$?P<<CxA8SD~}U"
    "hy#%!3P!kCgz?*p>v+$9tOn<RTVo#Rw8mQ_iyG*GlxY7YL*Ao$U)Bqbr^oz9T%Xa;B6f@54Au+TNbXg-gI)ap*;sYbB~Wm7CzT*u"
    "+4qlH?}yU0-g;9geZkb6Mj7WQx|&S9W+sBEi{}L6euj~4+xcXeP^=N&&G7BU`!ZNpbA%8wNW=$9*V~2BI(6}W;fDqJ?gohHE=RUM"
    "1i>Rs1SYceTAHSRg-vlngJfMS_+)7ICb|l<f#PY9(z(r4s@lI8M-U`Ab$-@ME-akq@FUUcdvT#^lK4FpH9@C68lnAOcR<n0U|Q_c"
    "(d|!`XzlMhUIrxI4C$Qn0ZIUUeUDTPOTvd5yV{Enmykzvn@O>zkZY-Cb@ic;IJ^)9lRTQ<<_W~Yq(Rl>Aq96Fe&g+KzWC7QX7xJH"
    "CS`S5cIoF};f2XFh*4n)ya*_E)f~y))R+X9RMdQ5h)hAeP**d<@>vRwb?Ifkfp~o(G-WHGm%sP@1DfDtV9XHxIs0;e2IRUeOrcM|"
    "LywXW`4m4muYd%<W}eZX5qjBH$)(O7$oNUgY`(7%>zuy5jzd!izKNfBG=vG0*Qtbb7XYD+fqm*VqZ4zF5~->tyIe&EHw=U`viDB%"
    "lIH8_@5L8lh|FwL5@(74uPL<sS9jA&aeqoIiNkDG!_}aenkN3hOw^e2yO1*6vw9&K8ruGr&GYNfr#)p*a(LT19sPYWd-k$F)^1j6"
    "5UKz1n9dP701))W6%>DuNxDr5?nhQjE&Qm?!mYnea{2LXfua0ev>5$=eo61&TM2?Ajjg-)XZQbq6CrL~p53YzDK5=Z%7_rf*eR#X"
    "uDe|6?HH;^0|VCaRoae~g7!PA#HNtoPxwxq`ln@jWhmROIE}`IqyiRzd$2ZF&N4U}mdg@1;)?U6vu`;H^DBS1{A6@QPVL<;3kv#}"
    "Iv24*PtPcw)}z?vf8Jz1aztk+<Ee$FysV6`S*#iSRpNUy=LYbR@JM_h&MTeB5Sza#QNQvdd$3R_LPg{(4Y-=@ohu>2#@tSHmKAN="
    "p>5fsxLV-m;C^*@AQ@PANJw?)|3?Mutx^xB@5);4AWiUv+qqQ739>Neo0uIL^2++Z18H}xSXlAF&;A*Hnv6}DYSt%W6c=S*n;()P"
    ">Ko5*K73`ya8CO?>W!HmUd{J}Z86OD<H(ahe(Ok9gaE(4o?nu!@s6rM^RFD*Wz8HF-UeZoKtMr=fy$z=b&qna5`?8P3zlEd;WMwx"
    "+_c;4P{%`c8R^d<XG+R<du$HxcmMMmlLoRVSM(?xo)|^gR8zL*!1MK5h~*9C#d@PF1f*^%7JC%V<#af%>q~4*8Ng7cGoh1rC5+56"
    "{v5ZJnwq@ycR}zbYpr526686Z5mCgLo>&>}dB8ji<@tGJIYVo50sq}c?OMC$7>Fu}&K#*vePzU@q_~86VS5zrHmeAM3_V9S^)C<y"
    "@sy2vGPB#=+CQ;8<EU*q1Ew%aE2l_8oM8HG#2=fH0YdzkOkN<%%WhEIMg3lXax*L!du0`2qe-sPKoT3LOJ-+CN*+4`hw4rOeO3Ls"
    "Y&2vBLpAmw)ezKlxVD(BU$4@9#ZdgY)l<XuC&fkibAe51B}*5TX(eE%y@%W@l3LN)*Wr-NYk#xY9n8(*8L@ic39!k|Q3dOzb|-WB"
    "!wQ<z0H12F_n?46{2n?^+ayLd=bIMjW6s9yZc*;9O;~@1m-XOuvIKE{1rzn9F_YW{`gybu$?u*IIP^*b(w&;(B_K2NFQCc!F}pfN"
    "Qe6U>d|~ywqJMcEXv>Av#Swk&?iZ37j<{>`QuNg_aEK?4gdjNx$Bqv&9waoS5kX%!vY08)KBvjPt6|ac!wOAJpnd8aF#CNQkO#;}"
    "@P5*r5U=J+TLFga3T#LXe5ULLCN<ETryRgSbhBt9pFgV=@wz@PWYcoRee46e5Y}qQSDcU!qwNF4G+bz{&+wq2yjfDtj8N9gwvQ&#"
    "Y~4S>Xh|3E9s;_=T8@%o0T4T(Iutk2%t)>B1%9q0{$YF3+eE$D>cTtv%b5(yNb_8N)rFq=^KW5BMZ5>8xeW$J+Gix`bSXVr&q{2s"
    "?-8kYHMlXd+~e79d`2_`4Splcq6`K42<7y^6{AjG)S~$@&fZIxXd-EH*Mt;%z2=w)-9a9<5=oYJhRgeyLK(_S8<5{t)QL{3@a^pd"
    "NE)s{*_AB!LW(3iPBxyn=A8C7jO)SMpo<iYR?-t86*GR2d~jl<%)4kpU|P7m^=Z23g6d_!s9kN7X^C;e?{W#i&m5*-oFw_k+QK+8"
    "atJazYp*QgtF@`B5<fBFrwr29)n)Yc<lUWedkDxM06l|vtk=lQWbavEskoq?8?nchu<{gU#Jz7eQ^b%n=QAqK56mD&ncVO4Kogns"
    "m!W$)%~Vs5J)axF^ukv>@Pe-5o-Z>)0_7Jn4{M?qu_e?rEpc4+26727bioPf)T^I0@iuw;uqh5aP_LBG;SCP2Khyv*eKml#JRC0;"
    "8<EcTAVmLAeUtAqBq*)-eKjC$PQCxBN=`0fuYsI*Ky?y8jS1(T#SvhNoc;<wZ%~}9$M@WD@P~Q1vT9UT%#|BFJv(4l-o+L=^+ve%"
    "pFSkyo`}bsT&Qjh5~vfM#cQ*v4G#&GDg*$9Tyl^kqRPf!GRx&MRhr;EHTdlU_hk;unq_s!`5QB-jzSXdMl0<4RyPMv+SWQg!(WWO"
    "{u}`C-ff;<VR&i8jTY^JkQ7Qtm49z)H@aF+XBR1f<x?rqnJkBm#6<<J+GJYad>G07U%h5JTzyN(b_ykLf5j5b{~t(;kEU!r5<jUW"
    "u#Fpl*bzPW*Eag~_biH<=%}l9v+<CSqiOtDFoxo9SjAJ=23`Mq4JJ8j-m~vmH%s(rT!-RUnq<>lM`8ih4<R<XC5&Wm7M?meXfP7T"
    "`e1q8H>;tiUd9GoX}u)VW8--5*rd0(%vW3<_JIX(5{>N`A`;&Rw{AdA9}cFnj4ucvV#f9Jn%+n+J5H`8*=;}tru&4jPqyu#R4z@T"
    ">57fueQ*VyD3&W~S5UvS9X&Qxjo-V#UX;qx`Fbj&WexBGOIw@Xk2ytn_9nbt^IEX<!bs#asY0XAnfq!>0SRPuCXP)!C&A*v@bM}T"
    "9_wOlgE<*o{Ew10Vg~P0{YGbT=SuNARWlf-55U4_Q>Wz<snGP-adZp2D@&T8*we`^o|b4Ia-?4GP6xHl9|=<4K8BvlsTFwNfszgj"
    "DewQhxNU9_At$xUX6wyfP>v+yi<Z}pC^}FTq`)lySFFA{v-HVgL*E<eXX!%KlsV%@N^>Z0cAHIowcvee{kZ(a&Dohy0e*$*PUtD%"
    "7AN=aA^hr1V~(6-4xsddz*!psR~NxB8lQ#FDa$Kahr&*h>P&0DgJWO~m523Xae3zj>=BN~00&P&HY?o5xz6e=$)1AFCGvXsoa+W4"
    "Q@b<UO>jicx?#Z4nAp~>FI=~Y7o(T^Rg`B7(U!25+E7bP+uOQMXpSTNiMR9yuXTV+Xp8>5#$5A%w<r+^GDOqgIU?6`B54f^eZhT7"
    "Oy1XWkDh<z;?{d4&Okd6iAokK&IqI9U{Aj^@`&v>>h2Si^MRDB4qtqa6*K{9tDcl*x%cz5!^kEv0r&5ak`=Fb<M1sMv<ni2N(qe!"
    "kaM{S3zsgeICEL!#r>DYFPwN;t!kK%$}xVF=voLSLZPYa`>LcG)Yf*+PP~1Uc6R>|PYKOdvvn2jHLhgPIakO7CI91AQ@T@zkqI4@"
    "uLW3k=XMv;{D1`PKtO_Th~dm|wx=(KKck+%m-n-O2(9dH$h#T4>DqN)>N2pka(Pifl`GySK!I+A%Q1ho4BJ(PIf0Mt3x@4=Ye%d?"
    "kK@@`)kJTRgd%pZ);th>y6`)l$EN2Nc!uES`w0@9Jiw4sYZ_!<vWaR8NuFPuMpc4J0i(%-?nE&DN}Xn&wy3csgaqPQH{pun<MC1?"
    "nDa-6UI_O}$z+KjahAm3)H2@UeLTY7x*(G2%-_~ejIDL`;1}gDOWyYOdR-6nGoTb)vm{AQ{}XrM>ot4eqJ-;Iys5QM`bnt6`#XXp"
    "xI@nM5*2Fr&*Mn)orS(Tiiqq#oZP9YJLY0@0FF=UvemI(hdGOXBE7J32eG3204&Yv_;X^YwpNRHaG<W=d7<&2<NQd6S?8WhEd<pb"
    "Z4`*N#`uV%$ADMa_MZ1HEz^2>y<^XyI4#F9f%m@C*XA`G87{Zu!bg?{@eX+n>yDQkjv>z=--Z!;voA>KmTkB@xPOAMpZpU#?YGf3"
    "5k0ZO?7QQH!Lx?AV|n5Y_N-E!-tE=lBrS@|AS9drXMK=vE?(FEa~B`yYdygj#B+OaL6ZD9Wbo`UY}8ST(Uo2T*i~c!*UnV_K9PPG"
    "(i^_}IDLQz-r##L=}Wto5a%!%^Zh$49ZXPQ6%iWslw0U_{;y5|9V~h8Q`?>7HnYA)CgacJUUYJuou-NuU)^IK*pvhudx3p5Uwjs8"
    "V@9jIPwv!Mtu!sxI54ma+U&#RS1DWJk$s?esu;D2tnrPU#pmE2XkUI#@Jd^|oX>`62%1YU*J_cu_GVI&$Kqj(Bljc6!FQ{-Vmvlv"
    "rY$QLH{L5-gg8%OX|EUpq{Uw<_5MQ-I8Ot6@zqea%#hpk)kd`>;<^U#UCs)@4d#A+ak@h00w&)zG&ZV}hE=0s#Qpb6`=KEX9)+yz"
    "#x<Gt>y*jmuzl8PxMb3hvsbcLXJPZ&SZdhPi~W~y2gx2>=-O0IA7JCd5ol&}BCI#0Y6cw;4n|9jypL$PHWA9k5nRzNm&dfNPG$oo"
    "DF2&mX`&^#4Y#+!LJllO43pD!Zj7f#amQQ*CX!Fuq_KTL=ODQ%Ha+a{o&8v;1NB#jO>j3REj3?|;<iyh(lySG6D-2|<DxI-n<jvQ"
    "6@Cp@Ena|uve;8u$2<o;s#3b)n$mgq`Eyn~4+Qvanjh>Od*RSm<!WI5Kz>_y>$>M%aZ$rpjDs)(eP%&Z`AXGU-okHCyES-d<AsOh"
    ")=YS0Jf*+&4<%1{$^P0-JVS!-t=u-j$2rU;aLl$&BE_RmRV97(*V|>|&h7NO&#$yLS>U?Fj0C^+m^5%H(LB|7GywvgI|%PFqutUQ"
    "(qalRea>JP+tip<!EXrxY>IIm)p1~UF*?Fh=kUpiI`!~U%CO2>8T5~b9bt%(jNuKuOS-YSCyfwy&Lad{^go#y20c-~uHD|~oG;w0"
    "uid+eP$>-4sEJJrW<&J^a_h(!3U31{p_WTeUF2Eo6=X0He-Vlwxb(Y7z24zUazM>2W0orIo72HH4wvzjMh&f_a(ba~M8Uw^iq_|?"
    "UJQ+*u5FfAT;!d<aj+7X4^AbKH7tb*dVrg=AD`e^B)wh$^-p=qEniryY$?ht<$_5XdiDShmuXFcR5F!JD-cl12=psdZSb_qc=1Mc"
    "`|kxt(c0vJGUCZ@uAD8dWo<7QSRD;lX4ugdE3Nd|^)$_D$|tTo5yY@AdaCqRpyUr(Cq)qpkq>Hmb7V>uO^JAu7<fGCit2HR=zk-d"
    ";kv-v8E}e(>4<x@PB7NQP%U-U>-qdL^*8gQzLDy)9jJCT*g)-(P1g7Pndfa*OiH4B0-G*-VpY`LqxjJ6vvBvt8+Jm!;^Gi4$y8;e"
    "W@&mq@79nAI3G0#N&gUa_Z++!^ZwByoZfgjt75e1fym4|@gS5_7jhoCNBl!lN<&qo@3qDSGaM}xjW}Uh46l=Ecbc5NshNK*Sby{X"
    "=b=Y6k_j|aaGE{%SQuSBf_(h(tkOe9N6?QUGw&Wjk%6T@A(>Zt&Ch!HS%s)LrzgSC(dh_Glii@B+gjat+~(F3bL0cyS&lT{^ok7_"
    ")s9$8pEn<e-1-BozeX97hx#VM63;~=a%UL>Ex-Jd={+$xXYX1(ZS?F~)TJ7RItvnv;x#j&z0OJGMpMLMaIHHgPfb^_eO<39V|ptt"
    "OsU8Stx$}CT;hb0(|aJ29q8zLw)S7DmAy^cr$OXv$%CqVfJ2j8+WC7hjAV0Ag#0+qhDGEKlJ%*gf>AjXb#_<wIN-BqXH8%MXzt+7"
    "KWOC4K1q+0D}Ab2P~m2|o5mo2v^rgwx*dVDmCF~;Ec&Q?UDXID1ajH;O0$}#Cee3+<C~WZ%@1mnJ&6p<AI~|!2`?q5vYyXu9|EQ{"
    "rO<=et$QpsDP$!g-dcOi@$y@+hC{d|#@~Y8F;zirtxbgNZr<%rodlTBvJ!=g%Qn{rNO*BlVD*%}<WdByFlNQKZAoYZ>+u8n<DiPn"
    "R=&R=srn0WQy>Fh%IRXd?tB#ghJ(n0<w=wJg=&}&j{ytR@PX{B)1~8pGq?v~8M-OVY?dY;??vBXt*wvCFb8QdJk3k`JH|9rW&f)%"
    "e2qxY^!4`Fg2s)-_@gRZ)CNq(I}`SStWMv+HTR6#0kMPNRG$!(nkqa_BEYwS2FQ@sajE17gVhX^Kd4JqZQ%9&Nz?7?ZTdy`BHv2P"
    "5fntKGzM=pqd&5bdyaFx8Yz{2(dQ7;*M{ZDSPyLdnHkXhlBn0#o~BF$5`4h&3d#d=fqd_FyT02Ioyqk(95XDLuVg1ssdqWG!fJSw"
    "kRr?VYd5Nwn%Edm^GeUhxDYfw=82*j3+q(AQ*2%um|oAJT0lwDRP1CxE0gGfawY^5tz)K8i9b@PH^LwOPE`A=I$AQApUUjS&hHmw"
    "ZlYB$l9V|Mdjlv$`OtvY!DTXeYihaMIP$m==~3r1?!c;%kr2zl09GB6U;zoVs#|K=#t3Ht2H~vc*Le<|4!w@iN|N~fYTD9o59PpP"
    "=w8!c<AfFyRd}x>v<(B!=mBGkt#KLAyQ1(JIsgf?Us;tnngL-K$shhmF8YU#v70IcIX2}8956*Spgz>J0J$bfo5(bu7JBPltLs?o"
    "E&VhxlCzInJOybTnN!f-Ng$eV^EKQY4=yD?#JlKmU)cJ8;BAxKod4$!i`+FZCI+v|hFlC;6cCzJ=&>_utozxWY9|3;)Yim;GejGP"
    "3WSfuBeJ1;g@D$1#ZyN6jqno)g@4EHEl66LvHeIxtbl72kX$)01A+%cY9~0kicVx)wd255p_vU1rz4TdL4?IWABDX1G@B}}$$?3n"
    ")QOCw1BIffk=hvcvn+Wtn28Xc=e2BkGN91nsMR+|3{BR|;f1f{BBvoG*ob)z-kmGSm^-)!3W_kUt)Dc6BX!H1F3JVBy4qZB0^q3D"
    "kAC@VXso@qY(>_*LZU2xJ;2>0RlBWVx>9+z1Nr?<_}3{*s(B|b5+&L10vf6ujr??t2xa56ZImNL8FPYv4G+3lBK{Dmgn<OI!Indo"
    "*B7>1WW@n?BJ#zVeT=#!=G(Yt#GI}xTDoO5C1`Y`lf3%0XeT0{neLwB+mC8g|Np9b-<Q&uum-|*Np*Aa;x({QB_>+h!doTupeTu0"
    ")oE_uyZ2zAn>nT|$pBpvy&RtVy#D}Vr}tq9m7gh$u+i$Bu%s8a$nQH=lKPYS37Dw<CV*u#DUkT5u*I)VohpP~0g-GbZ9G56y=`f="
    "Cy>0DqUI87dE!&yeE6~9;=crHdxM$U{k!O;fc#2H(MCvr^&;3f90x)<^jSCZJYQPx56aT*$BbSkMhwoD8r`7tTB;CQraqDk1}@;d"
    "<MvGDkx1wh!@H3f3h5I6P&@x}ULUlDE6e#Rc;_LK+4tiY35EO3tC>zX5qrQ4cSbmDP$OidWY^}5BJFUsKbTM44ump0R_l@d_V=5d"
    "aYaMiBbmSp{m>A?o<@%>JcE<q6~Aio5SEsB6L_wDMIL%PU63t5TX2TbKQrocj`^$ba((_V@_!@TQ7I<R*3~fURYsC#L}Q$#;zMbh"
    "Z_2qwiU@w~0o)%9>ILVA^VX-&YrqaH(v7C-x-+;Cf<B*==L=aw&R)i6lic(>2>H6AKv!P1QJIO4ZMZQMd?&}#posld)Nr6PH;JPq"
    "W{B#192Hu-bK*;G{pU4qu~+{Lfex1mnoqVGvFq+Y>Bq09cD6__D;#H#u_#vb0cI7#1Kb6IMvw-csDMEMO;H@19jC~iY9Z1}*UUI="
    "L4hok&QnZtncn&E1mKia0VTqrxo=BTQ0@|SI!mUPLPdKk49J^o$E9PTkYQ;d-62n(0VR=>r@)A=(GvuvE}!K_=qMue4)z1p^MXsg"
    "rXkjN>!r{9=2#HU3dj`@9oRh;fVn(gWI+A0CN@6Oy4cZY8eQ@K+i2ou!3yq?RgX5*2a^2Pi;~`vX(k~X)p7=Mh{x(l=NmMeba~F6"
    "$oAgi%H(4$UE&DAhSzI#dR{EMWmEI231YVASCY@b_wO@jKaGe{>>tx*Z-@Q^NyJ!zrS@ePCv_ToM!EoO$hb(=T-IDf3hE~m-c1+J"
    "aR00b070_oEgP#9M++iRitxb$7>(z`bq4b=Q`XPjeEx(hFL79^LZ`Y!+stySLCL?DfO7P2j#f+grb1JQGju~*At4kv{nWtAF(`ys"
    "mE|BeM5Z~#g@bHjH?hD>bBVPBLubcPSzjS_G$@MzkDIN&6Oof=O5FCc(MvS1UHsoSNp{ssptrb$7D_c*6#(D!bgN|QXt1;VrWEIM"
    "#X2Vb)y#$dj&NZ?XWdZ-`5(IW`Fxa^`^30jz_DBcU4BA!oLZptJ2!j9KVJi$j$;s?zp+P7#u>r3x6|2y=Fh+^yO@tUHcZUk)5nqL"
    "ued=EJh3<B@wKD!z}WC>#U?(WGLpE9p{^Q`<axlMZ_j9NZ4tSWAXvUf<QCB>V3|#xBmikvNeU3vpBxbXe-_H=2&k!Ga7?<-g}QOh"
    "`*{Ajqhu0%5;6PYNrbw_TMbp?lvb{NVB+CC2e3NtIL+%-tx-xpZEF*HjWTm*{#~C9MA)HKfDghqRbYuNR3gB3kmkHs_rMh@|BUgG"
    "q=r-x7g*m}T7`mvu%^#s%3)8IV+Y65nGOCq&jjFXjn$Ji#|>GL|J<aoGJqOS4uURL2;hJxPP{DX+!B^x7IB#!T5=tj#{e*r6QCnc"
    "=-}qy6w6G7z~mgR6FtRtZYzFe`0H`u<&e%Aq1j$fh0d*sc7HryQ{bSxZ+yJ?!c-g!HBn-cLm(S(FPp8AQHHU7#6Yi;%8kv3o&7KA"
    "$ui1BgQL`72QYD2k5$|G6{LcKl@a&5orgQ9lMGjKE#n!-a-TGPk^y62NC_4+7l}OgD+h7Din>)ZRgY@}2N`V$8UAe}oAk1FLb7OM"
    "g-!p9V}R1yaoJN<E~VrhqG(hD-O9HRH=j#|Ep6tuSEOhpn=+Kt)ZLvPaCsK0bJj_C4idzoRJZ0Y?3gvoDi_yHLZQ@55e~oUS7g;&"
    "2uZbESyJC8d<}636a*dcZ|ItmP<2^c9QF>bsM)FG7Px=ujQk=IruA5>^?!wiyX5_fC)@n&6GUGe`^iykQKzqW(3w>EU-k)}%hQ^d"
    "8@mX`jjF$gq_6Lqrq2f9@qvgUiwzzPE?F~&5^IY@H7I{4<0r_%uH1eTD)ezvd%6;h0~UuOWodAmrJzX}g={sYRIm%@htOiW^qQWA"
    "D|h#`h5%BZpy!i52Ku+CMMtgiC0++c?^O@!j;BqBf2GaYao}y;rTbpdp!Q6Te!TTT?u7Tnj0u6iI<eW5c%>9aHmnGV0}@wd78UBq"
    "nyqO#&y>c9;P`9}Rc^10?#eL)c560<0gWQcRCV5=j^+waB(>&Xz2f<@{vXP4oh&TPSYdh-wzFWc#2M?{Z_OWxT1fai;E4Z&_YQ9>"
    "5+37<i*9d0gLI^D-u95pK}`ZE%dIZ<W50WYyJlK<{a(xY)4x<m!kpk}Wxi6ZRa=?xA)vFGh>W#(MLSjc?9GGm!D1m_qvJ~in~VLU"
    "OD&g9mFP!O#mv0j+{4#yaBqRD0Q#Z#JZ6&1<Q>z4FH@B?*r_5Z8YxnUGJu%^x}M;67kH88rspTcLq3C!)JR7~X0#w;<+u6#;+iz$"
    "!zGMkWKM1^o;7V;tF9dg1*1nJybW&it3{Hg&j5eo5=V~QiAs`mQOE*Y29zUsQ-8Khx}i4R3pjxNyR`1v3FWj4OTUgM;AG53<s%r<"
    "7RvbwQ1kexESP?CoT&+&ItvA>OC<*hHG-`YWnb+lZak4O&lf1dKpn%2LNA%d1<HzNm)lD8<1$7duR&$GgZZz#Lz6t9V0xEZcIvMQ"
    "4g^UXs$4efn<QR|uVZm^^&R<$E%ibG8dcYh2h7G(?x3%AzdfwRWt7#|h$RvZX7LRH<slu~)nQPqyb<fG#$(`yk1n=JBy%3-HZj|x"
    "hxekeGPBs+E+_8v<9`Et`LYlf=Wg=woQBrARg|MKs1uc<z@-<A{W}#Ds}p*wi+ht&rAK<ZzU7@b(v^iMZ*@FC1R^6%7iC)|3_L@W"
    "+OHXo>DbK#*~C)82<nk<ulP027WAwIrZ@djhL8a2Ev+u2=B-|Jmc)h>?B?qf2V%EI*2-Moz_Ryp+aC+8&l-+}o4YyY1|DE9Ziv8~"
    "P6JNR((Uc1q(1*o#Z1Q4cJnyoDXw%k-kuR(vB<z$THEg-VucTaAbxaU5gtQ!j4^J0H_xN%Q;N_ei1L~DH147>%4jy<j?b?Gn3{kl"
    "FWF!J7)C}}dp8-8rE#R2rWneyYxS;-kKaf_q?H=Je~z`0($B#NR}_Gt!=#Cf?G40TQfE!O{)H^%9FkGtSkJu6ipF!0RTBDvXs5>G"
    "zx^XoLm#7=N)zO6tm4Q>yMvD~<&s$qLctzZ5;p93OJu(3s@!IAR9sK#elhU5(~;qptHC^oVPF^jlyMiFTv~7w{bJ37%Kg(r_ajcM"
    "RAD4~9}B?^K^dlfB0G101|6j79!A{)cPQqP+qrQw^6z@WsT}A5*#};2SCqcDH;u}L<?mP6T6blTnf+fmS@c|SF3K{CYrT&_IR&et"
    "3va(2dR3WgS?2_WpsQ2BmcneNbS2R}|999|$TCuw2P08K@s)s##j4tlc9s84k~OgnZpd$zv9b;rgGF^wES^X*ht`@43ZA^m(2qv2"
    "$C!VB+xR~t^DI{xu22DfpC%$E)MmH?<`f(i9`cjK&etOIj2L8j7EX&tncp%>i}v|&KA(G5D#1W=c77XdP>F%hMRm$WIv->{upht}"
    "E*h2n7*b!{6^LmqP|D|q=E|`~jZGDAZehfQa$Z;8^Au=YeD2C8+L$K|Cha}6{&#lVHx%#TfkQEq*U(LSXJukjfVYK)`&oN(8=K-u"
    "dCv0^T*%g@h@Bu3-~RuwDtK|9+HNA_$EEu(us21nK{3@zye#@r;>hV-mx&8BX$)#C+TkS8N5<xWu$2N-VSM!4-O1bE43d_R!DgzM"
    ";mohO>OvL;2`GPmHfHA#d?(A|!YA;_=P=sIX}8u!;fI&bKv(E0x`Xb&NcfjZi0e=T3q6XXqruE)-Xcq0$#S|`1EbNCCmGA>^0Gc;"
    "oc)&1kn~Br4hhihxOk}JYUInnsOEakDncMnq&Ma&fBA3czE(CWC=ly%63Y!HmPfIO>UVvYf_+wr6f#%fqP{pzC!n}tW$M&YYUItA"
    ")F8+MDk~Dejt4Ti=;JRzUvz9t5hVV>S<^K`fEsuPKD8ciI{^yhL#cH(y#Wly5(1A|dxko7F<<&v9nzvc%}xEKt`V;~Z(NSgIMdDG"
    "v?um~uVGJDV_`bkV@F_2pMH<e3HHV!tMR<kW<eON379MMg|J%{y_2t|Sq`x)$Z=kYtUm3s8%(noDFF*ZcT!L1zTi7^u$01^q63Yc"
    "f@j$$aj{FrR20qt{qUvsTW~=OyG{#27+Gc_m0#UJT$xk%ezGab)Zo76NXQ(8He)A;<Lofhn835(*4hg6tVt7-a1C3c>t4eA8Taa-"
    "Q_qLPvh~(-dA=L06!vE_HGgN?fDCooer}v;o!%p*15TO|SroB<Njuc$K*HWw4>cBQ0a#1pg-%f9#EO>QVJcgZt_j*hup?ojI}t6b"
    "1OcO?q)m!*aLp7!M!CvJADBV|Tbj+VoDLZ-Yq*`IPw+;A7{<}c=Ot}K-?{EOcPRp}3kw84!b8O6LB$?QJ;h77@ztO({`gY(KM56p"
    "#u0U*V&sn&>Psw+2cJ$P)B%Aq?ij+TKF@nLvv*e7{(C~}5GtAtV-MU|-gf^d-TfXli0s_X65zvjZ*{0Qsp_R>5i_i~V59QC7il)x"
    "#d2WKT_^1mFs4JWkzc*iClZ@O_}bn_RBtl@Tv%G~UOz6&5mCCH!fJh4p^}JhcbrY2Y};}v8t?^=fY71A*OpvWGu1c^`4D!!1khI>"
    "q|yr%Bq#Au4XAI2R=iB2^El&4T$={W<a7i<1?eiX#QlN73MMN5JnFj-wHK^@l}$^sJnVRVqr?C4{4P<1npI4wW_D95_%=MOu{uVp"
    "ebfA`F}gdlDKP9*F^P-;uX0jNG4}2b8sx0`K)57Uvb|(y+I|1PS7VpFP^N*@n>7W(d!&C|S~#2qoR(5pE1XWonxmyijHr&ErWb+n"
    "%bX4)<jouknR6`X{TLtPu&Qz#A~}QYft0Qok~LJ$^p*s*$!dA7fqy)CSg($`tLv6UUjg{guePNzs*;1~m;x}VHqo)Nj9GO^`Y33E"
    "-P|BSwtMPr2KMkO-o|+6LKle}2QCXTH<u1nM-uy8j10PbZ}%Avnh;l3(zp$e$c&HC!Bf)9TT^@&Dz6*Uq#=fBwQV-!v7tZVZ<A^m"
    "+5~yhJ$zET>^D9yK(PxZqu9>1XCawoTzyH{6Ka#K7UKSLgiH=7w*697q46$8Iv7p5!SD(^LfPc^o3F)-WR02;dvAyhNd+7TQZ)%U"
    "SHUb#sHlF58~Y}BpjE}h9fcQ%UIy<sBm$gc&tC$ADY|lFL3wG#T(Mgvn7MjDM!>$?)=m_P#lIiMPc1&r^Jg~bP|LvU>Xz$fU&5E3"
    "1=Li`OoYxy2EO1St|L|M5>Q+j)_v0)>3boJqqJnw7(cH(j)8d(78MZEjiK@%Cmy?@O3xWEuV|_}93pQqBNH)>lWmf_$9;Nc(&juf"
    "Sd>I_;%h=|7QRFv`2{JCG1lW`45Z$LY)>ih*Xg^pb&n*pq+yK0OJ^Na910jZ-g^8#>1&tKz=E8tLCcU-8?zlBHI%}h<iDJdzqD^u"
    "HlaIcCAQV`bD`vetyW1=oq2%wI;xg}m3xd61(0e&+yLrJfmQHOZcgj0GA%Sz7E6h&70^E5?+@k=?8BKhSnR!8hPZ_jrRUbO_P}}6"
    "Nw4Puz?fEDe?V?ATnfp}g8mI@J~DBWB@@H$>I0q%mPi6lQ+VcL?k;X*m%?5L^w+PSqt$^H;|rg3*aEQldJPm5#8H9bG6lxwEvuNp"
    "j&@_+rSKnH6)DZw{2Cm#7kpM#mJB#{;&Gh`W|@?LuRdd7V$uCxSsI1<cHI#_zk2~}DtJP~`X`sl$dKgjef5|mRyW-f#)ylEWWcS^"
    "mkSK4ux~DO&7%`HYk|F|(_d^|e%h~K>_7sZx-Q!LA&Qu!k;;Gv0p1y#=m26qTUjk=9%+4lbAv5iKFlE!2Vg*XsK`~t)VvF+5`qnI"
    "7b!}nRf-U4I8WBn)LmEO9v*WjpDjl3kSX1<mzZ&Q;aUO`@X2I7w%egS5)QX?5RqY1g<X#m@0aOa?t(?Jr5Swqy`-4NW=_=wIGFBv"
    "hd)dj9NCoyS^Di~XMPEyxa=8%4coI)M47L1e+UDzrwZzHYpcy+(bFE3o{H5vBRvqlfo_m?IlE72c+WC4pNXponIGX^#m@eK7#IF}"
    "l|p!$N|EvLg*<hW(j+YvBuz%*7jJrcC7e2ekhWI67yUiT7!um-QG}!sN&XM@+AA3-Ps?szE>b&eG?!tm|5R~r;|Q`PKq|mV##RLs"
    "{v`<CQa})*%nuiK0=n>@Dd+}+x_hUdOJ=`(wtq4OI4sA=$OtqEpTKJqBwN<DO<g|3&Q^grYcig-uq6D54P0*aCa+hLA>H#S3l4<`"
    "EuT-Be-|03;PebHhQN!$&$5Uxzw2j>++-!TxCWW3e1?yWPJ(XpiUVBQ^cVHexNLYwET$4%v9H-RzoYihE6MQ6ydWW<(E!bgOsD$c"
    "4Ek;cF`z`#6AK<JvLP>(L{`%}h37!DJ9P8XUwA_8M&<PKRwNe>>VFhq=-1Sq*mIOgXhRh1^wjWrgdpM8t<r&`?T*y)!%9fA)Wm*{"
    "*D{r%kkTEJ81cJ``QvkBHt{sPFMqr?^6|A*OVhx$i7kPTx#5TG&W7p3SN2S@W~seTuDvydPx2@mJ8hAWp0NrmnIP5o0;u5t-=?le"
    "4OX^Skx^rll>SUx7)3Y*k_nYgof3?ZAB!KKFzyN9yt2E|{T54h(=cxrb^o;MIB)A>%9nOWLTZ}Bszr~f)~3r(dg=^`7>Hv@AZ0U~"
    "2;Q_!+ZpqtJda3vVzX0g7QM+~M-6E3I_I*uR=1`4BI8Cud$UgRH3ye86J>BTC{eXrnh0ZErk-!eDHQ%dHu0IMh@Ss{)m*xz8u@77"
    "W0by+QNdRdC((-Ps3wz3SI(l$Jn)zAIRkVe>eTsa5Z_L=EU9w`zUJ_2qOv%S?oIHRCRM4mU}f(4RR&Q0ad+0ByR5(hW=b6d@v}pk"
    "-4!G+7x4Nu8y33ug!efJd;QPAkz*f?r3mB20Ldaj`GE!cOqghx1e=?1bD#m%sYRtYzjq8lkWMiUo959Z%cD_>aIXH{veynOTg>#C"
    "=Ga2h)OH^*V<5UED7c&>oR3v%RyTUC+GVeWT#A&D{f5D0*5+3ouc&K<>T~Q?Pj2ZuT6fO-mDmJj#`M`HNuYUR57eicL;V1cQFf`5"
    "Jm(&yeFkHCwh+z~QQDUuMDt6Fft&2)Hyr^qbV}Sn%`_5ipk`g2pB5U<gzt~U6R>ty-9?Om4_`}g-tnh&Cz{^%dH=w?^rSKfHd`7I"
    "&HVpzQpqh(uZMbBF{!Yi#|yP|rvLx|YnYK#kf}tY00DxN0g;OWz^R{fvBYQl0ssI200dcD"
)


def verify_chain_bounds():
    """Certify exact rational lower bounds v_0 . v_{u_d} > -(B_d / 1000) |v_0|^2
    along any blocker chain 0 = u_0 <- u_1 <- ... <- u_d for d = 1..7.
    """
    B_bounds = {1: 0}
    for d in range(2, 8):
        check(d in CHAIN_CERTS, f"Missing chain certificate for depth {d}")
        B_d, K, alphas = CHAIN_CERTS[d]
        check(isinstance(B_d, int) and B_d > 0 and isinstance(K, int) and K > 0, "Invalid chain header")
        check(len(alphas) == d, "Chain alpha length mismatch")
        n = d + 1
        W = [[0] * n for _ in range(n)]
        W[0][0] = 2 * B_d * K
        W[0][d] = 1000 * K
        W[d][0] = 1000 * K
        for r in range(1, n):
            a_r = alphas[r - 1]
            check(isinstance(a_r, int) and a_r >= 0, "Negative chain multiplier")
            # Subtract a_r * T_{r-1, r} where (T_{p,i})_{p,i}=(T_{p,i})_{i,p}=1, (T_{p,i})_{i,i}=-2
            W[r - 1][r] -= a_r
            W[r][r - 1] -= a_r
            W[r][r] += 2 * a_r
        check(is_strictly_pd_int(W), f"Chain matrix W^({d}) failed Bareiss PD check")
        B_bounds[d] = B_d
    return B_bounds


def enumerate_unlabeled_rooted_trees(n):
    """Generate all non-isomorphic unlabeled rooted trees on n vertices (root = 0)
    from scratch via canonical nested-tuple dynamic programming (OEIS A000081).
    """
    by_size = {1: [()]}

    def partitions(total, max_val):
        if total == 0:
            yield []
            return
        for first in range(min(total, max_val), 0, -1):
            for rest in partitions(total - first, first):
                yield [first] + rest

    for k in range(2, n + 1):
        trees_k = []
        for part in partitions(k - 1, k - 1):
            counts = {}
            for s in part:
                counts[s] = counts.get(s, 0) + 1
            choices = [
                list(combinations_with_replacement(by_size[s], counts[s]))
                for s in sorted(counts.keys(), reverse=True)
            ]
            for prod_choice in product(*choices):
                flat = []
                for grp in prod_choice:
                    flat.extend(grp)
                trees_k.append(tuple(sorted(flat)))
        by_size[k] = sorted(set(trees_k))

    parent_lists = []
    for tr in by_size[n]:
        p = [-1] * n
        nxt = [1]

        def build(node_tup, cur_id):
            for ch in node_tup:
                cid = nxt[0]
                nxt[0] += 1
                p[cid] = cur_id
                build(ch, cid)

        build(tr, 0)
        check(nxt[0] == n, "Tree vertex count mismatch")
        for idx in range(1, n):
            check(0 <= p[idx] < idx, "Invalid topological parent order")
        parent_lists.append(tuple(p))
    return parent_lists


class ByteReader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def read_byte(self):
        check(self.pos < len(self.data), "Unexpected EOF in certificate stream")
        b = self.data[self.pos]
        self.pos += 1
        return b

    def read_uvarint(self):
        val = 0
        shift = 0
        while True:
            b = self.read_byte()
            val |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                return val
            shift += 7
            check(shift <= 63, "Varint shift overflow")

    def read_svarint(self):
        zz = self.read_uvarint()
        return (zz >> 1) ^ -(zz & 1)


def make_gram_cut_int(n, c_vec, w_vec):
    """Exact symmetric integer matrix C_{rk} = -c_r w_k - w_r c_k representing
    (sum_r c_r v_r) . (sum_k w_k v_k) <= 0 as Tr(C M) >= 0.
    """
    return [
        [-c_vec[r] * w_vec[k] - w_vec[r] * c_vec[k] for k in range(n)]
        for r in range(n)
    ]


def verify_tree_certificate(reader, n, parents, B_bounds):
    depths = [0] * n
    for i in range(1, n):
        depths[i] = depths[parents[i]] + 1

    e_vecs = [[1 if k == i else 0 for k in range(n)] for i in range(n)]
    leaves_checked = [0]

    def verify_node(cut_mats):
        tag = reader.read_byte()
        if tag == 0:
            # Tag 0 ("C"): root pruned directly by Chain Lemma sum of 3 largest B_d < 1000
            check(len(cut_mats) == 0, "Chain tag only valid at root")
            top3 = sorted((B_bounds[depths[i]] for i in range(1, n)), reverse=True)[:3]
            check(sum(top3) < 1000, "Chain lemma root sum not strictly below 1000")
            return

        if tag == 1:
            # Tag 1 ("L"): Exact integer Farkas refutation leaf W > 0
            R = reader.read_uvarint()
            check(R > 0, "Leaf R must be strictly positive")
            mask = reader.read_byte()
            W = [[0] * n for _ in range(n)]
            W[0][0] = -R
            for k in range(n - 1):
                if (mask >> k) & 1:
                    a_k = reader.read_uvarint()
                    check(a_k > 0, "Zero alpha in active bitmask")
                    i_v = k + 1
                    p_v = parents[i_v]
                    W[p_v][i_v] -= a_k
                    W[i_v][p_v] -= a_k
                    W[i_v][i_v] += 2 * a_k
            n_b = reader.read_uvarint()
            prev_s = 0
            m_cuts = len(cut_mats)
            for _ in range(n_b):
                ds = reader.read_uvarint()
                s_idx = prev_s + ds
                prev_s = s_idx
                check(0 <= s_idx < m_cuts, "Cut index out of range")
                b_val = reader.read_uvarint()
                check(b_val > 0, "Non-positive sparse beta weight")
                Cm = cut_mats[s_idx]
                for r in range(n):
                    Wr = W[r]
                    Cr = Cm[r]
                    for col in range(n):
                        Wr[col] -= b_val * Cr[col]
            check(is_strictly_pd_int(W), "Farkas leaf matrix failed Bareiss PD test")
            leaves_checked[0] += 1
            return

        if tag == 2:
            # Tag 2 ("R"): Root Conic-3 split at apex i=0, direction c = e_0
            check(len(cut_mats) == 0, "Root split tag only valid at root")
            rem0 = list(range(1, n))
            c0 = e_vecs[0]
            for trip in combinations(rem0, 3):
                if B_bounds[depths[trip[0]]] + B_bounds[depths[trip[1]]] + B_bounds[depths[trip[2]]] < 1000:
                    continue
                w_sum = [1 if k in (0, trip[0], trip[1], trip[2]) else 0 for k in range(n)]
                b_cuts = [make_gram_cut_int(n, c0, w_sum)]
                out_s = [k for k in rem0 if k not in trip]
                for t in trip:
                    for k in out_s:
                        w_ord = [1 if m == t else (-1 if m == k else 0) for m in range(n)]
                        b_cuts.append(make_gram_cut_int(n, c0, w_ord))
                verify_node(b_cuts)
            return

        if tag == 3:
            # Tag 3 ("A"): Argmin / Minkowski-Radon disjunction along c in Z^n (n branches)
            c_vec = [reader.read_svarint() for _ in range(n)]
            for js in range(n):
                b_cuts = [make_gram_cut_int(n, c_vec, e_vecs[js])]
                for k in range(n):
                    if k != js:
                        w_ord = [1 if m == js else (-1 if m == k else 0) for m in range(n)]
                        w_rad = [3 if m == js else (1 if m == k else 0) for m in range(n)]
                        b_cuts.append(make_gram_cut_int(n, c_vec, w_ord))
                        b_cuts.append(make_gram_cut_int(n, c_vec, w_rad))
                verify_node(cut_mats + b_cuts)
            return

        if tag == 4:
            # Tag 4 ("3"): Conic-3 tetrahedral centroid disjunction at apex ai along c in Z^n
            ai = reader.read_byte()
            check(0 <= ai < n, "Invalid Conic-3 apex index")
            c_vec = [reader.read_svarint() for _ in range(n)]
            rem = [k for k in range(n) if k != ai]
            for trip in combinations(rem, 3):
                w_sum = [1 if k in (ai, trip[0], trip[1], trip[2]) else 0 for k in range(n)]
                b_cuts = [make_gram_cut_int(n, c_vec, w_sum)]
                out_s = [k for k in rem if k not in trip]
                for t in trip:
                    for k in out_s:
                        w_ord = [1 if m == t else (-1 if m == k else 0) for m in range(n)]
                        b_cuts.append(make_gram_cut_int(n, c_vec, w_ord))
                verify_node(cut_mats + b_cuts)
            return

        raise RuntimeError(f"Invalid certificate node tag {tag}")

    verify_node([])
    return leaves_checked[0]


def verify_lower_bound_9():
    B_bounds = verify_chain_bounds()
    expected_tree_counts = {4: 4, 5: 9, 6: 20, 7: 48, 8: 115}
    raw_bytes = lzma.decompress(base64.b85decode(CERT_STREAM_B85.encode("ascii")))
    reader = ByteReader(raw_bytes)
    total_trees = 0
    total_leaves = 0
    for n in (4, 5, 6, 7, 8):
        trees = enumerate_unlabeled_rooted_trees(n)
        check(len(trees) == expected_tree_counts[n], f"A000081 tree count mismatch at n={n}")
        leaves_n = 0
        for parents in trees:
            leaves_n += verify_tree_certificate(reader, n, parents, B_bounds)
        total_trees += len(trees)
        total_leaves += leaves_n
        sys.stderr.write(f"[lower] n={n}: refuted all {len(trees)} trees ({leaves_n} Bareiss PD leaves)\n")
    check(reader.pos == len(reader.data), "Certificate byte stream has trailing unread bytes")
    check(total_trees == 196, "Total tree count mismatch")
    return 9, total_leaves


# ---------------------------------------------------------------------------


if __name__ == "__main__":
    vertices, leaves = verify_lower_bound_9()
    # Euler V-E+F=2 and 2E>=3V imply 2F >= V+4.
    min_faces = (vertices + 5) // 2
    info = verify_mono_monostatic_exact(B_NUM, B_DEN, BOUND_IDX, SIMPLICES, verbose=True, exhaustive=True)
    print(json.dumps({"interval": [str(min_faces), str(info["F"])]}))
