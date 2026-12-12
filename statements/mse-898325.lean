import Mathlib

/-!
# 2√x ≥ 3 - 1/x for positive x

The question asks to prove `2√x ≥ 3 - 1/x`.
Formalized here for real `x > 0`.

Source: https://math.stackexchange.com/questions/898325
-/

namespace OMA.S_mse_898325

theorem main : ∀ x : ℝ, 0 < x → 2 * Real.sqrt x ≥ 3 - 1 / x := by
  sorry

end OMA.S_mse_898325
