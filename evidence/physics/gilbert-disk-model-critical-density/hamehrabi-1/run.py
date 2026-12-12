"""Rigorous check of a fresh-cell exploration certificate for the Gilbert disk model (unit connection distance), with
the whole-cell two-hop rule (README.md).

Given a design (lattice vectors a, b and a convex core polygon K inside the site's Voronoi cell H), it proves that from
every point of a parent's core the child site is reached with probability > 1/2 at the density LAM, so the exploration
dominates supercritical site percolation on the triangular lattice and lambda_c <= LAM.

Arithmetic: every corner is an exact rational (the design's binary floats converted exactly); the cell, and every
geometric test (convexity, containment, distances), is exact in fractions.Fraction; every area of a polygon inside a
unit disk, and every exponential, is an mpmath interval (iv, 113-bit, outward rounding; atan2 is widened by ATAN_PAD,
since mpmath rounds it outward only at the end), and only its rigorous end is used.
"""
import math
from fractions import Fraction as F

from mpmath import iv

iv.prec = 113
DIRS = {"a": (1, 0), "-a": (-1, 0), "b": (0, 1), "-b": (0, -1), "a-b": (1, -1), "b-a": (-1, 1)}
SUB = 4          # every fan triangle of the parent's core is cut into SUB*SUB small triangles
ATAN_PAD = iv.mpf([-2.0 ** -100, 2.0 ** -100])   # added to every atan2 result (its own error is below 2^-114)


# ------------------------------------------------------------------ exact plane geometry
def cross3(o, p, q):
    return (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])


def area(P):
    n = len(P)
    return sum(P[k][0] * P[(k + 1) % n][1] - P[(k + 1) % n][0] * P[k][1] for k in range(n)) / 2 if n >= 3 else F(0)


def convex_ccw(pts, what):
    """The polygon as exact rationals, counter-clockwise; it must be convex with no repeated corner and some area."""
    P = [(F(x), F(y)) for x, y in pts]
    if area(P) < 0:
        P = P[::-1]
    n = len(P)
    if n < 3 or area(P) <= 0:
        raise ValueError(f"{what}: no area")
    if len(set(P)) < n:
        raise ValueError(f"{what}: a repeated corner")
    # every corner on the left of (or on) every edge line, with distinct corners: a simple convex polygon, once around
    for k in range(n):
        if any(cross3(P[k], P[(k + 1) % n], p) < 0 for p in P):
            raise ValueError(f"{what}: not convex in this order")
    return P


def keep(P, v, c):
    """The part of the convex polygon P where v . p <= c (exact)."""
    s = [c - (p[0] * v[0] + p[1] * v[1]) for p in P]
    out = []
    for k in range(len(P)):
        p, q, sp, sq = P[k], P[(k + 1) % len(P)], s[k], s[(k + 1) % len(P)]
        if sp >= 0:
            out.append(p)
        if (sp >= 0) != (sq >= 0):
            t = sp / (sp - sq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return [p for k, p in enumerate(out) if p != out[k - 1]]


def lattice(a, b, reach):
    """Every nonzero lattice vector i a + j b of length at most `reach` (exactly)."""
    det = abs(a[0] * b[1] - a[1] * b[0])
    ni = math.ceil(float(reach) * math.hypot(float(b[0]), float(b[1])) / float(det)) + 1
    nj = math.ceil(float(reach) * math.hypot(float(a[0]), float(a[1])) / float(det)) + 1
    out = []
    for i in range(-ni, ni + 1):
        for j in range(-nj, nj + 1):
            t = (i * a[0] + j * b[0], i * a[1] + j * b[1])
            if (i, j) != (0, 0) and t[0] * t[0] + t[1] * t[1] <= reach * reach:
                out.append(t)
    return out


def cell(a, b):
    """The Voronoi cell of the lattice point 0, exactly, counter-clockwise. A lattice vector v longer than twice the
    cell's largest corner norm cannot cut it (|p| < |v|/2 gives p.v < v.v/2), and that is checked."""
    r = F(math.ceil(math.hypot(float(a[0]), float(a[1])) + math.hypot(float(b[0]), float(b[1])))) + 1
    H = [(-r, -r), (r, -r), (r, r), (-r, r)]
    reach = 2 * r
    for v in lattice(a, b, reach):
        H = keep(H, v, (v[0] * v[0] + v[1] * v[1]) / 2)
    assert 4 * max(p[0] * p[0] + p[1] * p[1] for p in H) < reach * reach
    return convex_ccw(H, "cell")


# ------------------------------------------------------------------ interval areas
def I(x):
    x = F(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def clamp01(x):
    return iv.mpf([min(max(x.a, 0), 1), min(max(x.b, 0), 1)])


def disk_area(P, c):
    """Interval enclosure of the area of the convex counter-clockwise polygon P (interval corners) inside the unit disk
    around c. Fan of the triangles (c, p, q) over the edges; each edge contributes sector(p, A) + triangle(c, A, B) +
    sector(B, q), A and B the points where the segment enters and leaves the disk (both at the foot of c on the line
    when it misses the disk: the formula is then continuous in all inputs)."""
    total = iv.mpf(0)
    n = len(P)
    for k in range(n):
        p = (P[k][0] - c[0], P[k][1] - c[1])
        q = (P[(k + 1) % n][0] - c[0], P[(k + 1) % n][1] - c[1])
        d = (q[0] - p[0], q[1] - p[1])
        a = d[0] * d[0] + d[1] * d[1]
        b = p[0] * d[0] + p[1] * d[1]
        cc = p[0] * p[0] + p[1] * p[1] - 1
        disc = b * b - a * cc
        s = iv.sqrt(iv.mpf([max(disc.a, 0), max(disc.b, 0)]))
        t1, t2 = clamp01((-b - s) / a), clamp01((-b + s) / a)
        A = (p[0] + t1 * d[0], p[1] + t1 * d[1])
        B = (p[0] + t2 * d[0], p[1] + t2 * d[1])
        for u, v in ((p, A), (B, q)):
            dot = u[0] * v[0] + u[1] * v[1]
            if not dot.a > 0:   # never between two points of one segment that misses c: guard against a degenerate input
                raise ArithmeticError("a sector of more than a right angle")
            total += (iv.atan2(u[0] * v[1] - u[1] * v[0], dot) + ATAN_PAD) / 2
        total += (A[0] * B[1] - A[1] * B[0]) / 2
    return total


# ------------------------------------------------------------------ the certificate
def fan(K):
    """Exact points of the parent's core and the small triangles (3 point indices) covering it: the fan from the mean of
    the corners (inside the convex core) to each edge, each fan triangle cut into SUB*SUB small triangles."""
    n = len(K)
    g = (sum(p[0] for p in K) / n, sum(p[1] for p in K) / n)
    grid = [(i, j) for i in range(SUB + 1) for j in range(SUB + 1 - i)]
    at = {ij: m for m, ij in enumerate(grid)}
    small = []
    for i in range(SUB):
        for j in range(SUB - i):
            small.append((at[i, j], at[i + 1, j], at[i, j + 1]))
            if i + j < SUB - 1:
                small.append((at[i + 1, j], at[i + 1, j + 1], at[i, j + 1]))
    index, pts, tris = {}, [], []
    for m in range(n):
        p, q = K[m], K[(m + 1) % n]
        local = []
        for i, j in grid:
            x = (g[0] + (i * (p[0] - g[0]) + j * (q[0] - g[0])) / SUB, g[1] + (i * (p[1] - g[1]) + j * (q[1] - g[1])) / SUB)
            if x not in index:
                index[x] = len(pts)
                pts.append(x)
            local.append(index[x])
        tris += [(local[u], local[v], local[w]) for u, v, w in small]
    return pts, tris


def certify(design, lam):
    """Raises unless the design proves lambda_c <= lam; returns {direction: (worst failure bound, small triangles)}."""
    lam = F(lam)
    a, b = (tuple(F(v) for v in design[k]) for k in ("a", "b"))
    if a[0] * b[1] - a[1] * b[0] == 0:
        raise ValueError("a and b do not span the plane")
    K = convex_ccw(design["core"], "core")
    H = cell(a, b)
    for k in range(len(H)):
        if any(cross3(H[k], H[(k + 1) % len(H)], p) < 0 for p in K):
            raise ValueError("the core is not inside the cell")
    if any((h[0] - p[0]) ** 2 + (h[1] - p[1]) ** 2 > 1 for h in H for p in K):
        raise ValueError("a cell corner is farther than 1 from a core corner")
    k_lo = I(area(K)).a                       # the core's area, from below
    Ki, Hi = [(I(p[0]), I(p[1])) for p in K], [(I(p[0]), I(p[1])) for p in H]
    pts, tris = fan(K)
    L, half = I(lam), iv.mpf(1) / 2
    report = {}
    for d, (i, j) in DIRS.items():
        dv = (i * a[0] + j * b[0], i * a[1] + j * b[1])
        xs = [(I(p[0] - dv[0]), I(p[1] - dv[1])) for p in pts]    # the parent's core, seen from the child at 0
        av = [disk_area(Ki, x).a for x in xs]
        hv = [disk_area(Hi, x).a for x in xs]
        worst = 0
        for t in tris:
            h = min(hv[m] for m in t)
            a_ = min(min(av[m] for m in t), h, k_lo)   # still a lower bound on the direct window; keeps a <= h, a <= k
            A_, H_, K_ = iv.mpf(a_), iv.mpf(h), iv.mpf(k_lo)
            fail = iv.exp(-L * H_) + iv.exp(-L * K_) * (1 - iv.exp(-L * (H_ - A_)))
            if not fail.b < half:
                raise ValueError(f"direction {d}: the failure bound {fail.b} is not below 1/2 at {lam}")
            worst = max(worst, fail.b)
        report[d] = (worst, len(tris))
    return report


# ------------------------------------------------------------------ the design and the claim
import json  # noqa: E402

DESIGN = json.loads(r"""{"a": [0.5364156675956648, 0.0], "b": [0.2682078337978324, 0.4645495951258348], "core": [[-0.2682078335469031, -0.09384725351054665], [-0.2665284732775769, -0.10793065962997027], [-0.26460662398897056, -0.12203253324616796], [-0.26246284417203064, -0.1360066557518254], [-0.26004980656374244, -0.15013982582228672], [-0.24901664105086116, -0.15929616272658242], [-0.2379865858738362, -0.16813979176100124], [-0.2267349297255536, -0.17685509887527825], [-0.21537802238898315, -0.18535117059033254], [-0.05282981115791992, -0.2791984241008802], [-0.03979354355202328, -0.28478575850524857], [-0.026620038115135383, -0.2901723250071692], [-0.013446203121170503, -0.29530281847840784], [-4.9784019489390707e-26, -0.30027965164457443], [0.013446203121169502, -0.29530281847840784], [0.026620038115135383, -0.2901723250071692], [0.03979354355202228, -0.28478575850524857], [0.05282981115791992, -0.2791984241008802], [0.21537802238898315, -0.18535117059033354], [0.2267349297255536, -0.17685509887527825], [0.2379865858738352, -0.16813979176100124], [0.24901664105086116, -0.15929616272658342], [0.26004980656374244, -0.15013982582228672], [0.26246284417203064, -0.1360066557518254], [0.26460662398897056, -0.12203253324616796], [0.2665284732775769, -0.10793065962997027], [0.2682078335469031, -0.09384725351054665], [0.2682078335469031, 0.09384725351054665], [0.2665284732775769, 0.10793065962997027], [0.26460662398897056, 0.12203253324616796], [0.26246284417203064, 0.1360066557518254], [0.26004980656374244, 0.15013982582228672], [0.24901664105086116, 0.15929616272658242], [0.2379865858738362, 0.16813979176100124], [0.2267349297255536, 0.17685509887527825], [0.21537802238898315, 0.18535117059033254], [0.05282981115791992, 0.2791984241008802], [0.03979354355202228, 0.28478575850524857], [0.026620038115135383, 0.2901723250071692], [0.013446203121170503, 0.29530281847840784], [-4.9784019489390707e-26, 0.30027965164457443], [-0.013446203121170503, 0.29530281847840784], [-0.026620038115135383, 0.2901723250071692], [-0.03979354355202228, 0.28478575850524857], [-0.05282981115791992, 0.2791984241008802], [-0.21537802238898315, 0.18535117059033254], [-0.2267349297255536, 0.17685509887527825], [-0.2379865858738362, 0.16813979176100124], [-0.24901664105086116, 0.15929616272658242], [-0.26004980656374244, 0.15013982582228672], [-0.26246284417203064, 0.1360066557518254], [-0.26460662398897056, 0.12203253324616796], [-0.2665284732775769, 0.10793065962997027], [-0.2682078335469031, 0.09384725351054665]]}""")
LOWER = "0.7698"   # Kong and Yeh, arXiv math/0610751: quoted, not computed here
HI = "3.195904"        # proved below: lambda_c <= HI

if __name__ == "__main__":
    report = certify(DESIGN, F(HI))
    for d, (worst, tris) in report.items():
        print(f"direction {d}: failure bound at most {float(worst):.12f} < 1/2 on all {tris} small triangles")
    print(json.dumps({"interval": [LOWER, HI]}))
