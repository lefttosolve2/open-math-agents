import Mathlib

/-!
# For which dimensions is the smooth Poincare conjecture true?

Source: https://en.wikipedia.org/wiki/generalized_Poincaré_conjecture
Credit: @phpoh

The generalized Poincare conjecture in the smooth (Diff) category is false in
general (Milnor's exotic 7-sphere) and known true in dimensions 1, 2, 3, 5, 6,
12, 56 and 61. The remaining open case is dimension 4 (equivalent to the PL case
there); beyond that, further even dimensions at or past 64 are conjectured not
to occur. This file states the open four-dimensional case using Mathlib's own
formulation ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere: every smooth
4-manifold homotopy equivalent to the standard 4-sphere is diffeomorphic to it.
-/

namespace OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true

/-- The smooth Poincare conjecture in dimension 4, the open case. -/
theorem main : ∀ (M : Type*) [TopologicalSpace M],
    ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4 := by
  sorry

end OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true
