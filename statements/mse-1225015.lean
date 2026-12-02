import Mathlib

/-!
# y^2 = 5x^2 + 17 has no integer solutions

The question asks to show that `y² = 5x² + 17` has no integer solutions.
Formalized here: for all integers `x y`, `y ^ 2 ≠ 5 * x ^ 2 + 17`.

Source: https://math.stackexchange.com/questions/1225015
-/

namespace OMA.S_mse_1225015

theorem main : ∀ x y : ℤ, y ^ 2 ≠ 5 * x ^ 2 + 17 := by
  sorry

end OMA.S_mse_1225015
