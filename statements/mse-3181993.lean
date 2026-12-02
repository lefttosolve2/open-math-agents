import Mathlib

/-!
# Solving x² - 2 < (7/2) x

The question asks for the solution set of the quadratic inequality `x² - 2 < 7x/2`.
Formalized here as `-1/2 < x < 4`.

Source: https://math.stackexchange.com/questions/3181993
-/

namespace OMA.S_mse_3181993

theorem main : ∀ x : ℝ, x ^ 2 - 2 < 7 / 2 * x ↔ (-1 / 2 < x ∧ x < 4) := by
  sorry

end OMA.S_mse_3181993
