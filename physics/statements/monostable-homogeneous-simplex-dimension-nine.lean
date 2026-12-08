import Mathlib

/-!
Formal statement of the physics problem monostable-homogeneous-simplex-dimension-nine: Is there a monostable homogeneous simplex in dimension nine?
https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @jswiergo.

The problem. Let Δ ⊂ ℝ⁹ be a nondegenerate 9-simplex of uniform density with centroid G (the mean of
its vertices). A facet F of Δ is stable if the orthogonal projection of G onto the affine hull of F lies in
the relative interior of F. Δ is monostable if exactly one of its 10 facets is stable. Question: is there a
monostable homogeneous simplex in ℝ⁹?

Encoding.
* ℝ⁹ is `EuclideanSpace ℝ (Fin 9)` (the standard inner product, so "orthogonal" is Euclidean).
* The simplex is given by its vertices `v : Fin 10 → ℝ⁹`; nondegenerate means `AffineIndependent ℝ v`.
* The centroid of the uniform solid simplex is the mean of its vertices, `centroid v`.
* The facet opposite vertex `i` is the convex hull of `v j`, `j ≠ i`. A point of its affine hull is
  `∑ j, w j • v j` with weights `w` vanishing at `i` and summing to 1; for an affinely independent `v` these
  barycentric weights are unique, and the point lies in the relative interior of the facet exactly when all
  weights `w j`, `j ≠ i`, are positive.
* The orthogonal projection of `G` onto the affine hull of the facet is the unique point `p` of that hull with
  `G - p` orthogonal to every edge direction `v j - v k` (`j, k ≠ i`) of the facet.
* So facet `i` is stable (`IsStableFacet v i`) iff there are weights `w` with `w i = 0`, `w j > 0` for `j ≠ i`,
  `∑ w = 1`, such that `p = ∑ j, w j • v j` satisfies `⟪G - p, v j - v k⟫ = 0` for all `j, k ≠ i`.
* Monostable: exactly one facet is stable (`∃! i, IsStableFacet v i`).

`main` states the affirmative answer: such a simplex exists. A disproof (`¬ main`) is the negative answer.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open scoped InnerProductSpace RealInnerProductSpace

/-- Points of ℝ⁹. -/
abbrev E := EuclideanSpace ℝ (Fin 9)

/-- The centroid of the uniform solid simplex with vertices `v`: the mean of the vertices. -/
noncomputable def centroid (v : Fin 10 → E) : E := (1 / 10 : ℝ) • ∑ j, v j

/-- Facet `i` (opposite vertex `i`) is stable: the orthogonal projection of the centroid onto its
affine hull has all barycentric coordinates (with respect to the facet's vertices) positive. -/
def IsStableFacet (v : Fin 10 → E) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ⟪centroid v - ∑ l, w l • v l, v j - v k⟫ = 0

/-- There is a nondegenerate homogeneous 9-simplex with exactly one stable facet. -/
theorem main : ∃ v : Fin 10 → E, AffineIndependent ℝ v ∧ ∃! i, IsStableFacet v i := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
