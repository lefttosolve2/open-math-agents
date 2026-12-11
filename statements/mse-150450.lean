import Mathlib

/-!
# Simplify -8x - 12 + 3x - 5x + 9

The question asks to simplify `-8x - 12 + 3x - 5x + 9`; the answer is `-10x - 3`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/150450
-/

namespace OMA.S_mse_150450

theorem main : ∀ x : ℝ, -8 * x - 12 + 3 * x - 5 * x + 9 = -10 * x - 3 := by
  sorry

end OMA.S_mse_150450
