"""A homogeneous mono-unstable convex polyhedron with 16 vertices.

Problem: fewest-vertices-homogeneous-mono-unstable-polyhedron
         (https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron)
Contract: certified.  Claim: 7 <= V_U <= 16.

The object.  P = conv(v_0, ..., v_14, w) where v_0 ... v_14 are the vertices of a
strictly convex polygon in the plane z = 0 (listed in counterclockwise order) and
w is a point strictly above that plane: a pyramid with a 15-sided base.  Its
vertices are the 16 listed points, its facets are the base and the 15 triangles
(v_i, v_{i+1}, w), and its edges are the base cycle and the 15 segments v_i w.

Why it settles the claim.  For a homogeneous solid with centre of mass G, a vertex
v is an unstable equilibrium exactly when (u - v) . (v - G) < 0 for every vertex u
adjacent to v (v is a strict local maximum of x -> |x - G| on the boundary).  The
program below computes G exactly (rational arithmetic; two independent ways, the
pyramid formula and the tetrahedral decomposition) and checks the strict
inequalities exactly: exactly one of the 16 vertices satisfies all of them.
Hence V_U <= 16, and with the published lower bound V_U >= 7
(Bozóki, Domokos, Kovács, Regős, arXiv:2401.17906) the interval [7, 16] contains V_U.

Nothing is approximated: every comparison is an exact comparison of integers or
fractions.Fraction values.  Last line: {"interval": ["7", "16"]}.
"""
import json
from fractions import Fraction as F

# 15 base vertices in the plane z = 0, counterclockwise, then the apex.
V = [
    [432478634, -413457091, 0],
    [682341742, -158483992, 0],
    [755883038, 133312576, 0],
    [713233061, 406358008, 0],
    [572360043, 664358901, 0],
    [338636301, 871780165, 0],
    [18142703, 999999020, 0],
    [-332684035, 864443371, 0],
    [-569050687, 656493841, 0],
    [-709704541, 397167150, 0],
    [-750819761, 129045712, 0],
    [-701130457, -122873567, 0],
    [-577136638, -329379535, 0],
    [-402777742, -472131179, 0],
    [-195007121, -543172017, 0],
    [-4314795, -542594493, 20776128],
]
K = 15                      # number of base vertices; V[K] is the apex


def sub(a, b):
    return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0]]


def base_area_centroid(P):
    """Area and area centroid of the base polygon (exact, shoelace formula)."""
    A = F(0)
    cx = F(0)
    cy = F(0)
    for i in range(K):
        x0, y0 = P[i][0], P[i][1]
        x1, y1 = P[(i + 1) % K][0], P[(i + 1) % K][1]
        cr = x0 * y1 - x1 * y0
        A += cr
        cx += (x0 + x1) * cr
        cy += (y0 + y1) * cr
    A /= 2
    return A, cx / (6 * A), cy / (6 * A)


def tetrahedral_centroid(P):
    """Centre of mass of the pyramid by exact tetrahedral decomposition.

    O = mean of the vertices is an interior point; the tetrahedra (O, triangle)
    over the triangulated boundary tile the solid.  Volumes are |det|/6.
    """
    n = K + 1
    O = [F(sum(P[i][j] for i in range(n)), n) for j in range(3)]
    faces = [list(range(K))] + [[i, (i + 1) % K, K] for i in range(K)]
    vol = F(0)
    mom = [F(0), F(0), F(0)]
    for f in faces:
        a = P[f[0]]
        for t in range(1, len(f) - 1):
            b, c = P[f[t]], P[f[t + 1]]
            d = abs(dot(sub(a, O), cross(sub(b, O), sub(c, O)))) / 6
            vol += d
            for j in range(3):
                mom[j] += d * (a[j] + b[j] + c[j] + O[j]) / 4
    return [m / vol for m in mom], vol


def main():
    P = [[F(x) for x in row] for row in V]
    n = K + 1

    # 1. the base is a strictly convex polygon in the plane z = 0
    for i in range(K):
        assert P[i][2] == 0
    for i in range(K):
        a, b, c = P[(i - 1) % K], P[i], P[(i + 1) % K]
        cr = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        assert cr > 0, ("base not strictly convex at", i)
    A, bx, by = base_area_centroid(P)
    assert A > 0
    # 2. the apex is strictly off the base plane
    assert P[K][2] != 0

    # 3. centre of mass: pyramid formula and independent tetrahedral decomposition
    G_pyr = [F(3, 4) * bx + F(1, 4) * P[K][0],
             F(3, 4) * by + F(1, 4) * P[K][1],
             F(1, 4) * P[K][2]]
    G_tet, vol = tetrahedral_centroid(P)
    assert G_pyr == G_tet, (G_pyr, G_tet)
    G = G_pyr
    assert vol > 0

    # 4. convexity and the assumed combinatorics: every vertex is strictly behind
    #    each facet plane (oriented by G, which is interior)
    faces = [list(range(K))] + [[i, (i + 1) % K, K] for i in range(K)]
    for f in faces:
        a, b, c = P[f[0]], P[f[1]], P[f[2]]
        nrm = cross(sub(b, a), sub(c, a))
        assert nrm != [0, 0, 0]
        if dot(sub(G, a), nrm) > 0:
            nrm = [-t for t in nrm]
        for idx in range(n):
            if idx in f:
                continue
            assert dot(sub(P[idx], a), nrm) < 0, ("not convex", f, idx)
    # G is strictly inside
    for f in faces:
        a, b, c = P[f[0]], P[f[1]], P[f[2]]
        nrm = cross(sub(b, a), sub(c, a))
        if dot(sub(G, a), nrm) > 0:
            nrm = [-t for t in nrm]
        assert dot(sub(G, a), nrm) < 0

    # 5. adjacency: base cycle + apex to every base vertex
    nb = {i: [(i - 1) % K, (i + 1) % K, K] for i in range(K)}
    nb[K] = list(range(K))

    # 6. unstable vertices: v such that (u - v).(v - G) < 0 for all neighbours u
    slacks = []
    for i in range(n):
        d = sub(P[i], G)
        slacks.append(max(dot(sub(P[u], P[i]), d) for u in nb[i]))
    unstable = [i for i in range(n) if slacks[i] < 0]
    assert len(unstable) == 1, unstable

    scale = max(abs(x) for row in V for x in row)
    print("vertices:", n, " facets:", len(faces), " volume:", float(vol))
    print("centre of mass G =", [float(g) for g in G])
    print("base area:", float(A), " base centroid:", (float(bx), float(by)))
    print("unstable vertices:", unstable, "(the only one is vertex", unstable[0], ")")
    print("relative margins (slack / scale^2):",
          ["%.3e" % (float(s) / (scale * scale)) for s in slacks])
    print("smallest positive slack:", float(min(s for s in slacks if s > 0)))
    print("published lower bound V_U >= 7 (Bozoki-Domokos-Kovacs-Regos, arXiv:2401.17906)")
    print(json.dumps({"interval": ["7", str(n)]}))


main()
