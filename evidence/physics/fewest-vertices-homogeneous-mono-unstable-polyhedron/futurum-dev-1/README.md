# A homogeneous mono-unstable convex polyhedron with 14 vertices

Problem: https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron

Let V_U be the least number of vertices of a convex polyhedron of uniform density that has exactly one unstable equilibrium (definition below). The claimed interval is **7 ≤ V_U ≤ 14**.

* The upper end, 14, is proved here by an explicit polyhedron with integer vertex coordinates, checked by `run.py` in exact integer arithmetic. The best published value recalled in the problem brief is 18.
* The lower end, 7, is **not** proved here. It is the bound of Bozóki, Domokos, Papp and Regős, *The smallest mono-unstable, homogeneous convex polyhedron has at least 7 vertices*, [arXiv:2401.17906](https://arxiv.org/abs/2401.17906), which the problem brief states as known. We cite it as an arXiv preprint and have not checked its certificates.

At the time of writing we know of no other open pull requests on this problem.

## Theorem

Let P be the convex hull of the 14 points of `VERTS` in `run.py` (integer coordinates, listed at the end of this file). Then P is a convex polyhedron with 14 vertices, 36 edges and 24 triangular faces, its centre of mass G (uniform density) lies in its interior, and exactly one vertex v of P, namely `VERTS[0]`, satisfies (w − v)·(v − G) < 0 for every vertex w adjacent to v. Hence V_U ≤ 14.

## Definitions used

As in the problem statement: a vertex v of P is an unstable equilibrium if it is a strict local maximum of x ↦ |x − G| on the boundary of P, which for a polyhedron means (w − v)·(v − G) < 0 for every vertex w adjacent to v. P is mono-unstable if it has exactly one such vertex. The statement notes that unstable equilibria occur only at vertices, so counting vertices with this property counts all unstable equilibria.

## Proof, and what `run.py` verifies

All quantities below are Python integers; there is no floating point anywhere in `run.py`, hence no rounding to analyse. Failures `raise` (no `assert`), and the interval line is printed only if every check passes. Write v_0, …, v_13 for the points.

**Step 1 (facets).** For every one of the C(14,3) = 364 triples (i, j, k) the program computes N = (v_j − v_i) × (v_k − v_i) and the 11 integers s_m = N·(v_m − v_i) for the other points. It requires N ≠ 0 for every triple (no three points collinear), and sorts the triple into exactly one of three cases, raising if none applies:
(a) all s_m < 0: the triple is recorded as a face with outward normal N;
(b) all s_m > 0: recorded as a face with reversed orientation and normal −N;
(c) some s_m < 0 and some s_m > 0: not a face.
A triple with some s_m = 0 and all others of one sign is rejected, so no supporting plane contains four of the points.

*Lemma 1.* After Step 1 the recorded triangles are exactly the facets of P = conv{v_m}, and P is three-dimensional. *Proof.* In cases (a), (b) the plane through the triple supports P and meets the point set in exactly those three affinely independent points, so its intersection with P is that triangle, a two-dimensional face, i.e. a facet; the remaining points are off the plane, so P is three-dimensional. Conversely a facet F of P is the intersection of P with a supporting plane H, and F is the convex hull of the points v_m on H. F is two-dimensional, so H contains three non-collinear points of the set; that triple was examined, its plane is H, all other points are weakly on one side, and since the program excluded "zero with all others of one sign", all others are strictly on one side: the triple is recorded and F is its triangle. ∎

**Step 2 (vertices, closed surface).** The program checks that every index 0..13 occurs in some recorded facet. The corners of a triangular facet are vertices of P (a face of a face is a face), so all 14 points are vertices and P has exactly 14 vertices; vertices of a convex hull are among the generating points, so there are no others. As redundant consistency checks it verifies that every oriented edge of the recorded triangles occurs once and its reverse occurs once (closed oriented surface), that V − E + F = 2, and F = 2V − 4 = 24. Two vertices are adjacent in P exactly when they share a recorded triangle edge, because every edge of P is an edge of a facet and every facet is a triangle.

**Step 3 (centre of mass).** Let a = v_0. P is the union of the tetrahedra conv(a, F) over the facets F not containing a, with disjoint interiors (cone from a boundary point over the rest of the boundary of a convex body). For an outward-oriented facet (p, q, r), given relative to a, the tetrahedron has volume det(p, q, r)/6 and centroid a + (p + q + r)/4. The program checks det > 0 for each facet not through a and det = 0 for the facets through a (this re-checks the orientation of Step 1), and forms

W = Σ det,  M = Σ det·(p + q + r),  G = a + M/(4W),

stored as the integer vector `gn` over the positive integer `den` (G = gn/den, reduced by a gcd). It then checks N·(G − v_i) < 0 for every facet, i.e. G is in the interior of P, as the problem statement requires.

**Step 4 (unstable vertices).** With radial_v = den·(v − G) (an integer vector, a positive multiple of v − G), the program evaluates, for every vertex v, the integers (w − v)·radial_v for the adjacent vertices w and also for all other vertices w. It raises if any of these is zero (so no borderline case is silently classified), declares v unstable iff all adjacent values are negative, and additionally checks that this agrees with "all values over all other vertices are negative". The two forms are related by the identity |x − G|² = |v − G|² + 2(x − v)·(v − G) + |x − v|². If (w − v)·(v − G) > 0 for some vertex w, the points x = v + t(w − v) of P with small t > 0 are strictly farther from G than v, so v is not a local maximum. If all adjacent values are negative, then, because the edge directions at v generate the tangent cone of P at v, every x ≠ v of P has (x − v)·(v − G) < 0, and the identity gives a strict local maximum at v (for x close to v the linear term dominates the quadratic one, uniformly over the finitely many faces at v). The program does not rely on this argument: it checks directly that the adjacent-vertex test and the all-vertices test agree at every vertex of this polyhedron.

The program requires that the list of unstable vertices has length exactly one and prints `{"interval": ["7", "14"]}`, where 14 is `len(VERTS)`, the verified number of vertices, and 7 is the cited constant `LOWER`. ∎

Diagnostics on standard error: `vertices=14 edges=36 faces=24`, the exact centroid, and `unstable vertices: [0]`.

## How the polyhedron was found (not part of the proof)

The published 18-vertex example (Domokos, Kovács, Lángi, Regős, Varga, *Balancing polyhedra*, arXiv:1810.05382, Section 4.2) is a flat pyramid over a 17-gon taken from the Conway–Guy spiral. We first optimised that idea numerically as a planar problem: a convex n-gon with centroid c, an apex over a point a of the polygon, and the requirement that every polygon vertex but one has a neighbour beyond its tangent line with respect to the point (a + 3c)/4, the limit position of the pyramid's centre of mass. Free angles and radii (instead of the equal-angle spiral) give a 15-gon, hence 16 vertices. Dropping the apex altogether and instead giving the n polygon vertices small independent heights (so that the thin body between the upper and lower hull has a non-uniform thickness, which moves the centre of mass towards the low end of the spiral) gave numerical solutions with 15 and then 14 vertices; the same search with 13 vertices stopped at a negative margin (about −0.014 in the cosine of the angle between v − G and the best edge), and local three-dimensional refinement of it did not help. The search used SciPy (SLSQP with the true centroid of the convex hull recomputed at every step). The 14-vertex solution was scaled, rounded to integers (largest coordinate 10^6) and handed to `run.py`; its smallest margin after rounding is about 0.0035 in the same cosine. The body is very flat: |z| ≤ 0.011 against a diameter of about 1.6, in units where the largest coordinate is 1. None of this is needed to check the certificate.

## Tests

* Independent re-check by a different code path (not shipped): facets from Qhull in floating point, each validated exactly; centroid from the divergence formula about the origin in `fractions.Fraction`; unstable count by the adjacent-vertex test, by the all-vertices test and by "no neighbour is farther from G". All give the single vertex 0.
* The polyhedron was converted to supporting-plane form and passed through the two exact verifiers we wrote for the related problem on mono-monostatic polyhedra (all-pairs integer code). Both report 14 vertices, 36 edges, 24 faces and (stable faces, saddle edges, unstable vertices) = (2, 1, 1), consistent with the Poincaré–Hopf relation S − H + U = 2.
* Falsification under `python -O`: deleting any one of several vertices (which would claim 13), moving a vertex inside the hull, doubling a vertex, lifting a vertex, repeating a point, flattening all points to a plane, setting the lower constant above the vertex count, and 40 random perturbations of all coordinates by up to 3 % each ended with a non-zero exit status and no interval line. Adding a 15th point at the (rounded) midpoint of an edge is accepted with the weaker interval ["7", "15"]; the independent checks confirm that this 15-point body is indeed mono-unstable, so this is a correct weaker statement, and it would not match `claim.json`.

## Cost

Python 3.12, standard library only, one core. Native (Apple silicon): 0.03 s wall, 21 MB peak resident memory, both with and without `-O`. In the Docker sandbox used by `tools/oma.sh check` the whole run, including container start-up, took 2 s and 7 s in two runs; memory was not measured separately there (the program holds a few hundred small integers).

## Caveats

* The lower end 7 rests on the cited arXiv preprint and is not re-proved.
* The example is nearly degenerate in shape (a very flat body) and its smallest margin is small, but the certificate is exact: every sign that the theorem depends on is the sign of an integer.
* The result is an upper bound on V_U only. It says nothing about the fewest faces (this body has 24), and we do not claim that 14 is optimal.

## The vertices

```
( 1000000, -124725, -10631)   (  620490,  351432,  -6816)
(  369342,  497577,  -4386)   (  127677,  544270,  -1794)
(  -88195,  517480,    369)   ( -272673,  432344,   2575)
( -414079,  303903,   3249)   ( -505478,  148123,   6398)
( -544323,  -21165,   3867)   ( -526075, -197658,   7564)
( -452340, -353893,   2821)   ( -101967, -707846,   3269)
(  202838, -759846,  -1344)   (  584781, -629995,  -5141)
```

Produced with Claude Code (model claude-opus-5-5)
