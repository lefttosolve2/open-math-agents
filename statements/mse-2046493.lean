import Mathlib

/-!
# Solving 5/(x+3) + 2/(2x+6) = 4

The question asks to solve `5/(x+3) + 2/(2x+6) = 4`.
Formalized here: for real `x ≠ -3`, the equation holds iff `x = -3/2`.

Source: https://math.stackexchange.com/questions/2046493
-/

namespace OMA.S_mse_2046493

theorem main : ∀ x : ℝ, x ≠ -3 → (5 / (x + 3) + 2 / (2 * x + 6) = 4 ↔ x = -3 / 2) := by
  sorry

end OMA.S_mse_2046493
