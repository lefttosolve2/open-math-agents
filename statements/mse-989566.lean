import Mathlib

/-!
# x³ - 3x² - 3x + 7 has a positive real root

The question asks to show that `x³ - 3x² - 3x + 7` has a positive real root.
Formalized here: there is `x > 0` with `x³ - 3x² - 3x + 7 = 0` (the intermediate value theorem on `[1, 2]`).

Source: https://math.stackexchange.com/questions/989566
-/

namespace OMA.S_mse_989566

theorem main : ∃ x : ℝ, 0 < x ∧ x ^ 3 - 3 * x ^ 2 - 3 * x + 7 = 0 := by
  sorry

end OMA.S_mse_989566
