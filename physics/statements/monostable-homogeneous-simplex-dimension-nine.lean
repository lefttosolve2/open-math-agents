import Mathlib

/-!
# Monostable homogeneous simplex in dimension nine

Source: https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
Credit: @gabriellignelli

A `d`-simplex of uniform density with centroid `G` is *monostable* if exactly one of its facets is
stable, a facet being stable when the orthogonal projection of `G` onto its affine hull lies in its
relative interior. The question (open exactly in dimension 9: none exist for `d ≤ 8`, and they
exist for `d ≥ 10`) is whether such a simplex exists in `R^9`. The statement below is the positive
form, as the contract words it: existence of ten affinely independent points in `R^9` such that
exactly one facet contains the projection of the centroid in its relative interior.

Encoding: for a facet `k`, let `P` be a convex combination of the facet vertices with strictly
positive barycentric coefficients `c`. The differences `v (k.succAbove i) - v (k.succAbove 0)`
span the facet's direction space, so requiring `G - P` to be orthogonal to all of them says
exactly that `P` is the orthogonal projection of `G` onto the facet's affine hull; strict
positivity says `P` lies in the facet's relative interior.
-/

namespace OMA.S_monostable_homogeneous_simplex_dimension_nine

open Finset

/-- Ten affinely independent points in `R^9`, with exactly one facet `k` such that the orthogonal
projection of the centroid `(1/10) • ∑ i, v i` onto the affine hull of `{v i | i ≠ k}` has
barycentric coefficients that are all strictly positive (equivalently, lies in the relative
interior of that facet). -/
theorem main : ∃ v : Fin 10 → EuclideanSpace ℝ (Fin 9),
    AffineIndependent ℝ v ∧
    ∃! k : Fin 10, ∃ c : Fin 9 → ℝ,
      (∑ i, c i = 1) ∧
      (∀ i, (0 : ℝ) < c i) ∧
      (∀ i, inner ℝ ((10 : ℝ)⁻¹ • (∑ j, v j) - ∑ j, c j • v (k.succAbove j))
        (v (k.succAbove i) - v (k.succAbove 0)) = 0) := by
  sorry

end OMA.S_monostable_homogeneous_simplex_dimension_nine
