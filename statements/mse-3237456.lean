import Mathlib

/-!
# 5x² - 2xy - 8x + 2y² - 2y + 5 ≥ 0, with equality only at (1, 1)

The question asks to prove `5x² - 2xy - 8x + 2y² - 2y + 5 ≥ 0` for all real `x, y`, and to say when equality occurs.
Formalized here: the inequality, and equality iff `x = 1` and `y = 1`.

Source: https://math.stackexchange.com/questions/3237456
-/

namespace OMA.S_mse_3237456

theorem main : ∀ x y : ℝ, 5 * x ^ 2 - 2 * x * y - 8 * x + 2 * y ^ 2 - 2 * y + 5 ≥ 0 ∧ (5 * x ^ 2 - 2 * x * y - 8 * x + 2 * y ^ 2 - 2 * y + 5 = 0 ↔ x = 1 ∧ y = 1) := by
  sorry

end OMA.S_mse_3237456
