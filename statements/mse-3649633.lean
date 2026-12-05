import Mathlib

/-!
# 1/x^4 < 1/x^3 - 1/(x+1)^3 for x >= 2

The question asks to prove `1/x⁴ < 1/x³ - 1/(x+1)³` for `x ≥ 2`.
Formalized here for real `x ≥ 2`.

Source: https://math.stackexchange.com/questions/3649633
-/

namespace OMA.S_mse_3649633

theorem main : ∀ x : ℝ, 2 ≤ x → 1 / x ^ 4 < 1 / x ^ 3 - 1 / (x + 1) ^ 3 := by
  sorry

end OMA.S_mse_3649633
