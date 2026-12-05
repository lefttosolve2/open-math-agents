import Mathlib

/-!
# Minimum of ((x+1/x)^6 - (x^6+1/x^6) - 2)/((x+1/x)^3 + x^3 + 1/x^3)

The question asks for the minimum value of `((x+1/x)⁶ - (x⁶+1/x⁶) - 2)/((x+1/x)³ + x³ + 1/x³)`; its AM-GM attempt takes `x > 0`.
Formalized here over real `x > 0` (for `x < 0` the expression equals `3(x + 1/x) ≤ -6` and has no minimum): the least value is `6`.

Source: https://math.stackexchange.com/questions/994458
-/

namespace OMA.S_mse_994458

theorem main : IsLeast {y : ℝ | ∃ x : ℝ, 0 < x ∧ y = ((x + 1 / x) ^ 6 - (x ^ 6 + 1 / x ^ 6) - 2) / ((x + 1 / x) ^ 3 + x ^ 3 + 1 / x ^ 3)} 6 := by
  sorry

end OMA.S_mse_994458
