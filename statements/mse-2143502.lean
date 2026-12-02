import Mathlib

/-!
# (xy + 2)^2 + (x - 1)^2 + (y - 1)^2 > 1

The question asks how to prove `(xy + 2)^2 + (x - 1)^2 + (y - 1)^2 > 1` for real `x`, `y`.
Formalized here: the inequality for all real `x` and `y`.

Source: https://math.stackexchange.com/questions/2143502
-/

namespace OMA.S_mse_2143502

theorem main : ∀ x y : ℝ, (x * y + 2) ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 > 1 := by
  sorry

end OMA.S_mse_2143502
