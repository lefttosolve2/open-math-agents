import Mathlib

/-!
# The compound inequality 0 < (2x - 4)^(-1) < 1/2

The question asks for the solutions of `0 < (2x - 4)^(-1) < 1/2`.
Formalized here: for real `x`, the compound inequality holds iff `3 < x`.

Source: https://math.stackexchange.com/questions/4251461
-/

namespace OMA.S_mse_4251461

theorem main : ∀ x : ℝ, (0 < (2 * x - 4)⁻¹ ∧ (2 * x - 4)⁻¹ < 1 / 2) ↔ 3 < x := by
  sorry

end OMA.S_mse_4251461
