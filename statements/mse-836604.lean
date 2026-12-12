import Mathlib

/-!
# A linear inequality in one unknown

The question asks for the solution of `3x + 2/4 ≤ x + 7/2`.
Formalized here: for real `x`, the inequality holds iff `x ≤ 3/2`.

Source: https://math.stackexchange.com/questions/836604
-/

namespace OMA.S_mse_836604

theorem main : ∀ x : ℝ, 3 * x + 2 / 4 ≤ x + 7 / 2 ↔ x ≤ 3 / 2 := by
  sorry

end OMA.S_mse_836604
