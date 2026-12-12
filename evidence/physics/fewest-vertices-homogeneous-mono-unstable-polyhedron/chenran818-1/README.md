# A homogeneous mono-unstable polyhedron with 16 vertices

Claim: the fewest vertices of a homogeneous mono-unstable convex polyhedron
satisfies **7 ≤ V_U ≤ 16**.

The upper end is new: the published constructions (Domokos, Kovács, Lángi,
Regős and Varga, *Balancing polyhedra*, Ars Math. Contemp. 19 (2020) 95–124;
quoted as 18 vertices and 18 faces in Bozóki, Domokos, Kovács and Regős,
arXiv:2401.17906) have 18 vertices.  The lower end 7 is the theorem of
Bozóki–Domokos–Kovács–Regős (arXiv:2401.17906, *The smallest mono-unstable,
homogeneous convex polyhedron has at least 7 vertices*).

## The object

`P = conv(v_0, …, v_14, w)` where `v_0, …, v_14` are the vertices of a strictly
convex polygon in the plane `z = 0`, listed counterclockwise, and `w` is a point
strictly above that plane: a pyramid with a 15-sided base.  The 16 vertices are
listed in `run.py` (integer coordinates, common scale about 10^9).  The facets
are the base and the 15 triangles `(v_i, v_{i+1}, w)`; the edges are the base
cycle and the 15 segments `v_i w`.

The base is a "spiral" polygon, and the apex is close to the base plane near one
side, in the spirit of the Conway–Bezdek–Domokos construction but with two fewer
vertices.  The polyhedron has 16 faces as well, so the same certificate gives
`F^U ≤ 16` (the published bound is 18).

## The verification (`run.py`)

For a homogeneous solid with centre of mass `G`, a vertex `v` is an unstable
equilibrium exactly when `(u − v)·(v − G) < 0` for every vertex `u` adjacent to
`v` (it is then a strict local maximum of `x ↦ |x − G|` on the boundary; on each
face `|x − G|²` is convex, so the edge conditions are also sufficient).

`run.py` works in `fractions.Fraction` throughout and checks, exactly:

1. the 15 base vertices are coplanar (`z = 0`) and form a strictly convex polygon
   (every consecutive cross product is positive); the apex is off the plane;
2. the centre of mass, computed in two independent ways — the pyramid formula
   `G = (3/4)·c_base + (1/4)·w` with `c_base` the area centroid of the base, and
   the exact tetrahedral decomposition over the triangulated boundary — agrees;
3. the polyhedron is convex with the stated facets (every vertex strictly behind
   every facet plane, oriented by the interior point `G`), and `G` is interior;
4. exactly one of the 16 vertices satisfies all the strict inequalities of the
   instability test.  It is `v_6 = (18142703, 999999020, 0)`; its slack is about
   `−5.2·10^17`, and the smallest slack among the other 15 vertices is
   `3.12·10^11 > 0` (relative to the squared scale `10^18`: `−0.119` versus
   `+3.1·10^-7`), so the conclusion is stable under the integer coordinates used.

The program runs in a few hundredths of a second and prints
`{"interval": ["7", "16"]}`.

## How the object was found

Starting from the published 18-vertex example P2 (Domokos et al.; the vertex
coordinates are in Table 7.4 of F. Kovács's dissertation, *An algorithmic
approach to the mechanical equilibria of convex polyhedra*, BME 2025), we merged
two adjacent base vertices of its 17-gon base and re-optimised the remaining
base vertices and the apex continuously (a max-min of the 16 strict inequality
margins with the convexity of the base as constraints), then rounded the
coordinates to the integers used here and re-verified everything exactly.  The
search is not part of the certificate: `run.py` checks only the explicit finite
object.

## Scope

This improves the upper end only; `V_U ≥ 7` is quoted from the published
lower-bound theorem and is not re-proved here.  The object is very flat (the
apex height is about `2·10^7` against a base diameter of about `1.8·10^9`); the
problem's definition of a mono-unstable polyhedron imposes no nondegeneracy
condition, and all inequalities above are strict, so the flatness is harmless.
