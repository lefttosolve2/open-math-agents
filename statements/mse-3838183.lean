import Mathlib

/-!
# x² + 3x + 1/x ≥ 15/4 for x > 0

The question asks to prove `x² + 3x + 1/x ≥ 15/4` for every positive real `x`.

Source: https://math.stackexchange.com/questions/3838183
-/

namespace OMA.S_mse_3838183

theorem main : ∀ x : ℝ, 0 < x → x ^ 2 + 3 * x + 1 / x ≥ 15 / 4 := by
  sorry

end OMA.S_mse_3838183
