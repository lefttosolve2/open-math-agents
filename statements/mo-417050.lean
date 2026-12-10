import Mathlib

/-!
# Reduced Voronoi cells and the circumcenter test for a triangle (Delaunay criterion)
Source: https://mathoverflow.net/questions/417050

Setting of the question (Differentiable Surface Triangulation): `V` is a finite set of sites, the
Voronoi cell of `v` is the intersection of the half spaces `H_{v<m} = {x | dist x v <= dist x m}`
over all other sites `m`, and for a candidate triangle `t = (v_j, v_k, v_l)` the reduced cell of a
vertex ignores the three vertices of `t`.  A triangle belongs to the triangulation `T` iff its
circumcenter `c` lies in the full Voronoi cells of its three vertices.

Claim (answers the asker's Questions 2, 3 and 4): for any triangle in the plane whose vertices lie
in `V`, with `c` its circumcenter,
1. for each vertex, `c` lies in its Voronoi cell iff it lies in its reduced cell (so the missing
   direction of Question 3 holds, and the triple intersection of Question 2 is equivalent);
2. `c` lies in the reduced cell of one vertex iff it lies in the reduced cell of any other, so
   `c` lies in the intersection iff it lies in the union (Question 4);
3. both are equivalent to the empty circumcircle property: no other site of `V` is strictly inside
   the circumcircle.
(Question 1 holds by the definition `reducedCell`, which is the intersection over `V \ {j,k,l}`.)
-/

namespace OMA.S_mo_417050

abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The half space `H_{p<q}` of points at least as close to `p` as to `q`. -/
def halfSpace (p q : P) : Set P := {x | dist x p ≤ dist x q}

/-- The Voronoi cell of the site `v` in the site set `V`. -/
def voronoiCell (V : Finset P) (v : P) : Set P := ⋂ m ∈ V.erase v, halfSpace v m

/-- The reduced Voronoi cell of `v`, ignoring the sites in `S` (the vertices of the triangle). -/
def reducedCell (V S : Finset P) (v : P) : Set P := ⋂ m ∈ V \ S, halfSpace v m

theorem main : ∀ (V : Finset P) (T : Affine.Triangle ℝ P), (∀ i, T.points i ∈ V) →
    (∀ i, T.circumcenter ∈ voronoiCell V (T.points i) ↔
        T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i)) ∧
    ((T.circumcenter ∈ voronoiCell V (T.points 0) ∧ T.circumcenter ∈ voronoiCell V (T.points 1) ∧
        T.circumcenter ∈ voronoiCell V (T.points 2)) ↔
      (T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points 0) ∧
        T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points 1) ∧
        T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points 2))) ∧
    (∀ i j, T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) ↔
        T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points j)) ∧
    (∀ i, T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) ↔
        ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter) := by
  sorry

end OMA.S_mo_417050
