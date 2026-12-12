# fewest-vertices-homogeneous-mono-unstable-polyhedron: V_U <= 14, and a mono-unstable polyhedron with 11 faces

Claim (`claim.json`): the interval **[7, 14]** for V_U.

`run.py` certifies, in exact arithmetic, two explicit homogeneous convex polyhedra with exactly one unstable
equilibrium:

| body | given as | vertices | edges | faces | (S, H, U) |
|---|---|---:|---:|---:|---|
| A | 14 integer points | **14** | 36 | 24 | (2, 1, 1) |
| B | 11 integer half-spaces | 18 | 27 | **11** | (2, 1, 1) |

* Body A gives V_U <= 14 (published record: 18). **This end is not new on this site**: when this folder was
  written, four open pull requests on this problem already claimed 14 vertices (the earliest dated 8 December
  2026). Body A was found independently and is a different polyhedron, but it only ties them.
* Body B concerns the *separate quantity* of the statement, the fewest faces of a homogeneous mono-unstable
  polyhedron: it has **11 faces**. The published constructions have 18 faces; the lowest face count we saw in the
  open pull requests is 16 (a pyramid over a 15-gon). The contract's interval is about V_U only, so this face
  bound is not part of `claim.json`; it is stated here and checked by `run.py` (the run fails unless body B has
  exactly 11 faces and exactly one unstable vertex).
* The lower end 7 is **not** computed here. It is the theorem of Bozoki, Domokos, Papp and Regos
  (arXiv:2401.17906) quoted in the problem statement. We did not check their certificates, and we make no claim
  about the lower bounds of 9 asserted in two of the open pull requests.

## What run.py checks (exact arithmetic only)

Body A is the list `VERTICES`. Body B is `{x : A x + B y + C z <= D}` for the 11 integer rows of `PLANES`; its
vertices are computed as exact rational points: every triple of planes with non-zero determinant is solved by
Cramer's rule, and the point is kept iff it satisfies all 11 inequalities. The program requires that every such
point lies on exactly three planes (the polyhedron is simple) and that every plane carries a vertex.

For each body, with Python integers and `fractions`:

1. the convex hull is computed by exhaustive search: a triple of points spans a facet plane iff all points lie
   weakly on one side; the facet is the set of all points in that plane, ordered as a strictly convex polygon.
   Every point must be a corner of a facet (so all listed points are vertices), every edge must lie in exactly
   two facets, and V - E + F = 2. For body B the number of facets must equal the number of planes (11), and the
   edge graph must equal the graph "two vertices share two of the planes", an independent way to get adjacency;
2. the centroid G of the uniform solid is computed by signed tetrahedra over the facets, twice (apex at the origin
   and apex at the vertex mean); the two rational results must be equal;
3. for every vertex v the exact rational m(v) = max over adjacent vertices w of <w - v, v - G> is evaluated. By
   the statement's definition v is an unstable equilibrium iff m(v) < 0. The program requires m(v) != 0 for all v,
   exactly one vertex with m(v) < 0 and m(v) > 0 for all others, and that the test over *all* other vertices w
   (normal-cone form) gives the same answer.

Faces and edges are classified as well (stable faces S, saddle edges H), with strict inequalities, and
S - H + U = 2 is asserted. No floating-point number enters a decision; floats only print the normalised margins
cos angle(w - v, v - G). Body A: unstable vertex -0.593, the other 13 between +0.0087 and +0.0095. Body B:
unstable vertex -0.606, the other 17 at least +0.0041. Run time: about 0.1 s, standard library only.

## How the bodies were found

Both are thin plates (laminae). For a plate, the horizontal position of the centre of mass is the centroid of the
outline weighted by the thickness, which is a concave function, and a vertex on the rim is unstable iff it is a
local maximum of the distance to that point in the planar sense. A homogeneous planar polygon always has two such
maxima; a non-constant thickness moves the centre of mass and leaves a Conway-type double spiral with one maximum.

* Body A: all 14 vertices are on the rim, slightly above or below the mid-plane in a zigzag whose amplitude grows
  away from the unstable vertex. Found by CMA-ES on the 42 coordinates, removing one vertex at a time from the
  18-vertex flat spiral pyramid of Domokos, Kovacs, Langi, Regos and Varga.
* Body B: start from a "generalised pyramid" (a base plane and one plane through each side of a 13-gon, each with
  its own slope: 14 faces), then optimise the planes freely (maximising the smallest margin, sequential quadratic
  programming in trust boxes) and remove one plane at a time: 14 -> 13 -> 12 -> 11 faces, with float margins
  0.062, 0.049, 0.034, 0.007. The planes were then rounded to integers (body B, margin 0.0041 after rounding).
  With few faces the side walls are tilted, so their top and bottom corners both lie on the outline and the
  18 vertices form a much finer spiral than 11 faces would suggest.

## What we did not find (no claim)

* No 13-vertex body. In the exact thin-plate limit (rim polygon plus heights; the centre of mass is then the
  xy-centroid of the hull for any vertical scale) local optimisation gives a best smallest margin of +0.0112 for
  14 rim vertices and -0.0075 for 13, and -0.021 for 12 rim vertices plus one interior vertex; making the plate
  thick lowers the margin quadratically. Searches away from plates (three- and four-chain bodies, random
  ellipsoidal starts) found nothing. This is numerical evidence about these families only, not a lower bound.
* No 10-face body: the same descent, and a single-roof wedge variant with eight tilted walls, stop at smallest
  margins between about -0.01 and -0.03 for 10 faces (local optimisation only).

## Independent checks done outside run.py

* A second implementation (scipy's Qhull triangulation, each triangle then validated exactly as lying on a
  supporting plane; exact `Fraction` centroid from the vertex mean; instability tested against all other
  vertices) gives for body A: 14 vertices, unstable vertex only index 0; for body B: 18 vertices, 11 distinct
  supporting planes, exactly one unstable vertex.
* A separate f64 engine (Rust, gift-wrapping hull, half-space input) gives the same (S, H, U) for both bodies.
