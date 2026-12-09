import Mathlib

/-!
# Maximum of (7x+2y)/(2x+2) + (3x+8y)/(2y+2) on [0,1]² is 5

The question asks for the maximum of `(7x+2y)/(2x+2) + (3x+8y)/(2y+2)` for `0 ≤ x, y ≤ 1`. Answer: `5`, attained at `x = y = 1`.

Source: https://math.stackexchange.com/questions/3476984
-/

namespace OMA.S_mse_3476984

theorem main : IsGreatest {t : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ t = (7 * x + 2 * y) / (2 * x + 2) + (3 * x + 8 * y) / (2 * y + 2)} 5 := by
  sorry

end OMA.S_mse_3476984
