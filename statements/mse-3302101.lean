import Mathlib

/-!
# Solving x + y = 5, x² + y² = 13

The question asks for ways to solve the system `x + y = 5`, `x² + y² = 13`.
Formalized here: the real solutions are exactly `(2, 3)` and `(3, 2)`.

Source: https://math.stackexchange.com/questions/3302101
-/

namespace OMA.S_mse_3302101

theorem main : ∀ x y : ℝ, x + y = 5 → x ^ 2 + y ^ 2 = 13 → (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  sorry

end OMA.S_mse_3302101
