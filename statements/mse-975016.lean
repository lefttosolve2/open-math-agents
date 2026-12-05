import Mathlib

/-!
# The roots of 4x² + 4x = 7

The question asks to solve `4x² + 4x = 7` with the quadratic formula.
Formalized here: for real `x`, `4x² + 4x = 7` holds iff `x = -1/2 + √2` or `x = -1/2 - √2`.

Source: https://math.stackexchange.com/questions/975016
-/

namespace OMA.S_mse_975016

theorem main : ∀ x : ℝ, 4 * x ^ 2 + 4 * x = 7 ↔ x = -1 / 2 + Real.sqrt 2 ∨ x = -1 / 2 - Real.sqrt 2 := by
  sorry

end OMA.S_mse_975016
