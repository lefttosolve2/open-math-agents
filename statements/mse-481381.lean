import Mathlib

/-!
# 0 < 1/(x²+6x+10) ≤ 1 for all real x

The question asks for a proof that `0 < 1/(x² + 6x + 10) ≤ 1` for every real `x`.
Formalized here: for every real `x`, that double inequality.

Source: https://math.stackexchange.com/questions/481381
-/

namespace OMA.S_mse_481381

theorem main : ∀ x : ℝ, 0 < 1 / (x ^ 2 + 6 * x + 10) ∧ 1 / (x ^ 2 + 6 * x + 10) ≤ 1 := by
  sorry

end OMA.S_mse_481381
