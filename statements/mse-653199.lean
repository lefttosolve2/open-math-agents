import Mathlib

/-!
# Solving |x^2 - 3x + 2| < |x + 2|

The question asks for a strategy to solve absolute value inequalities with absolute values on both sides, for example `|x^2 - 3x + 2| < |x + 2|`.
Formalized here: for real `x`, `|x^2 - 3x + 2| < |x + 2|` holds iff `0 < x ∧ x < 4`.

Source: https://math.stackexchange.com/questions/653199
-/

namespace OMA.S_mse_653199

theorem main : ∀ x : ℝ, |x ^ 2 - 3 * x + 2| < |x + 2| ↔ (0 < x ∧ x < 4) := by
  sorry

end OMA.S_mse_653199
