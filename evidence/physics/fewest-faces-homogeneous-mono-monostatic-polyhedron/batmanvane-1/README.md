# A homogeneous mono-monostatic polyhedron with 123 faces: 6 <= F* <= 123

`run.py` contains an explicit convex polyhedron with 123 faces, 363 edges and 242 vertices, given by 123
integer half-spaces `A x + B y + C z <= D`, and proves in exact integer and rational arithmetic that the
uniform solid has exactly one stable face, exactly one unstable vertex and no saddle edge, with no
degenerate equilibrium. This gives the upper end 123. The lower end 6 is not re-proved here: it is the bound
quoted in the problem statement (every homogeneous polyhedron with a single unstable vertex has at least
7 vertices, arXiv:2401.17906).

## Where the polyhedron comes from (credit)

The body is **not mine** except for one step. It is the 124-face polyhedron of pull request #222345 by
@futurum-dev with one further face removed. Its integer half-spaces were read as data from the `DATA` string
of that `run.py` (parsed, not executed); none of its code is used. All of the shape, in particular the
elongated form with the unstable vertex near one end, is the work of that submission. The contribution here
is small: 124 -> 123.

(An earlier version of this pull request held a 266-face body obtained in the same way from the 281-face
body that pull request #219908 by @Oceanswave contained on the morning of 7 December 2026. Both of those pull
requests had passed it by the time it was opened.)

What was done:

1. Write the solid as `{x : b_i . x <= 1}`, centre on the centroid `G` and put `a_i = b_i / (1 - b_i . G)`,
   `v_k = vertex_k - G`. Face `i` is not an equilibrium iff some `j` has `a_j . a_i > |a_i|^2`; vertex `k` is not
   an equilibrium iff some `l` has `v_l . v_k > |v_k|^2`. The margins `a_j . a_i / |a_i|^2 - 1` and
   `v_l . v_k / |v_k|^2 - 1` are smooth in the plane coefficients while the combinatorial type is fixed.
2. Polish by sequential linear programming: pick for every face and vertex its best partner, differentiate
   all margins exactly (automatic differentiation of vertices, volume and centroid), and solve
   `max m  s.t.  margin_r + J_r d >= m, |d| <= Delta` (HiGHS); accept the step if the true smallest margin
   grows. On the 124-face body this raised the smallest margin from about `4e-8` to about `3e-6` and then only
   crept: about half of the 366 margin constraints were within a factor two of the smallest one.
3. Delete one face and repair with the same program. Each of the 124 faces was tried; exactly one removal
   could be repaired (smallest margin positive again). After it, no further single removal could be repaired
   in one more full round.

The 124-face body is close to saturated for this kind of local step: nearly every face meets its condition
only barely, in long chains of narrow faces. I do not expect much more from removal and repair alone; this is
an impression from the search and not a result.

The search used floating point (NumPy, SciPy/Qhull, JAX, HiGHS) and is not part of the certificate.

## What `run.py` proves, and why it is rigorous

All numbers are Python integers or `fractions.Fraction`; no float occurs. `TRIPLES` (the three planes through
each vertex) is a certificate that is checked, not trusted.

1. **Vertices.** Each triple has independent normals; Cramer's rule gives the point as a homogeneous integer
   vector. It lies on exactly its three planes and strictly inside the other 120 half-spaces, so it is a simple
   vertex of `P`.
2. **Completeness and boundedness.** For each listed vertex and each of the three plane pairs through it,
   exactly one other listed vertex lies on the same pair. The segment between them is `P` cut by that line
   (both ends are extreme points), i.e. an edge. So every edge at a listed vertex is bounded and ends at a
   listed vertex. The graph of a polyhedron is connected, hence the list is the whole vertex set, `P` has no
   unbounded edge, `P` is a bounded polytope and `P = conv(vertices)`. Euler's relation is checked too.
3. **Faces.** Every plane carries a single cycle of at least three vertices; no two planes coincide. So `P`
   has exactly 123 facets.
4. **Centroid.** All `D > 0`, so the origin is interior. Each face is fan-triangulated along its cycle and the
   tetrahedra (origin, triangle) are summed exactly: `6 vol = |det|`, centroid `(p+q+r)/4`. `G` is checked to
   be strictly inside every half-space.
5. **Faces as equilibria.** With the foot `G + lambda n_f` of `G` on the plane of `f`, the sign of
   `n_j . foot - D_j` is evaluated for all `j != f` after clearing positive denominators. The maximum is never
   zero (nondegenerate); it is negative for exactly one face (the foot is in the open face: stable) and
   positive for the 122 others (the foot is outside `P`).
6. **Vertices as equilibria.** `v` is unstable iff `<v - G, w - v> < 0` for all other vertices `w`. For 241
   vertices a neighbour `w` with a strictly positive value is exhibited, so `v - G` is outside the closed normal
   cone (no equilibrium, not on its boundary). The remaining vertex is tested against all 241 others and every
   value is strictly negative.
7. **Edges as equilibria.** For each of the 363 edges the parameter `tau` of the foot of `G` on the edge line is
   computed exactly; it is never 0 or 1. When `0 < tau < 1`, the vector foot `- G` is written as
   `alpha n_f + beta n_h` in the outward normals of the two faces of the edge; the edge would be a saddle iff
   `alpha > 0` and `beta > 0`. This never happens.

So `(S, H, U) = (1, 0, 1)`, consistent with `S - H + U = 2`. There is no numerical error to analyse: every
comparison is a comparison of exact integers. The smallest margin of the rounded integer body is about
`2.4e-6` in the normalisation of step 1 (floating-point figure, for orientation only).

Runtime: 1 to 3 s on one core, standard library only.

## Tools

Claude Code (claude-fable-5-2) wrote the search code and the verifier. References: arXiv:2609.07827 (first
explicit examples), arXiv:2401.17906 (lower bound), pull request #222345 (the 124-face starting body), pull request #219908 (starting
body of the earlier version).
