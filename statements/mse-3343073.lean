import Mathlib

/-!
# For every real y there is a real x with x² + yx − 1 = 0

The question asks to prove `∀ y ∈ ℝ, ∃ x ∈ ℝ, x² + yx − 1 = 0`.
Formalized here as stated.

Source: https://math.stackexchange.com/questions/3343073
-/

namespace OMA.S_mse_3343073

theorem main : ∀ y : ℝ, ∃ x : ℝ, x ^ 2 + y * x - 1 = 0 := by
  sorry

end OMA.S_mse_3343073
