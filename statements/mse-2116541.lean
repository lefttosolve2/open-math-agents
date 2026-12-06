import Mathlib

/-!
# If sin B = 3 sin(2A + B), then 2 tan A + tan(A + B) = 0

The question: given `sin B = 3 sin(2A + B)`, prove `2 tan A + tan(A + B) = 0`. Added hypotheses: `cos A ≠ 0` and `cos(A + B) ≠ 0`, so that both tangents in the claim are defined. Writing `B = (A + B) − A` and `2A + B = A + (A + B)` and expanding gives `sin(A+B) cos A = −2 sin A cos(A+B)`, which is the claim after clearing denominators.

Source: https://math.stackexchange.com/questions/2116541
-/

namespace OMA.S_mse_2116541

theorem main : ∀ A B : ℝ, Real.sin B = 3 * Real.sin (2 * A + B) → Real.cos A ≠ 0 → Real.cos (A + B) ≠ 0 → 2 * Real.tan A + Real.tan (A + B) = 0 := by
  sorry

end OMA.S_mse_2116541
