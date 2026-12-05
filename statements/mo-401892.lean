import Mathlib
/-! # From some priori estimates can we estimate higher Sobolev norm?
https://mathoverflow.net/questions/401892

Necessary special case of the proposed estimate: take p=3 on the unit ball in
13 dimensions and fix the trace identically one. Its fractional Sobolev norm
is fixed and positive, as are all its boundary L^r norms. We use the cube of
the Sobolev norm and the fourth power of the target norm.
-/
namespace OMA.S_mo_401892
open MeasureTheory Metric
open scoped ContDiff ENNReal
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 13)
def D : Set E := ball 0 1
noncomputable def energy (u : E → ℝ) : ℝ :=
  ∫ x in D, (|u x| ^ 3 + ‖fderiv ℝ u x‖ ^ 3)
noncomputable def fourth (u : E → ℝ) : ℝ := ∫ x in D, |u x| ^ 4
theorem main : ∀ A : ℝ, 0 < A → ∃ B : ℝ, ∀ u : E → ℝ,
    ContDiff ℝ ∞ u → (∀ x ∈ sphere (0 : E) 1, u x = 1) → energy u ≤ A → fourth u ≤ B := by sorry
end
end OMA.S_mo_401892
