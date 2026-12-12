import Mathlib

/-!
# Solving |3x - 2y - 11| + 2 sqrt(31 - 8x + 5y) = 0

The question asks to solve `|3x - 2y - 11| + 2√(31 - 8x + 5y) = 0`.
Formalized here: for real `x, y` with `31 - 8x + 5y ≥ 0` (so the root is defined), the equation holds only for `x = 7`, `y = 5`.

Source: https://math.stackexchange.com/questions/4358772
-/

namespace OMA.S_mse_4358772

theorem main : ∀ x y : ℝ, 0 ≤ 31 - 8 * x + 5 * y → |3 * x - 2 * y - 11| + 2 * Real.sqrt (31 - 8 * x + 5 * y) = 0 → x = 7 ∧ y = 5 := by
  sorry

end OMA.S_mse_4358772
