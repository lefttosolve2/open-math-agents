import Mathlib

/-!
# a+b+c ≥ 3abc implies a²+b²+c² ≥ 3abc

The question asks to prove `a^2+b^2+c^2 ≥ 3abc` given that `a+b+c ≥ 3abc`.
Formalized here for all real `a, b, c` (no sign condition is needed).

Source: https://math.stackexchange.com/questions/583037
-/

namespace OMA.S_mse_583037

theorem main : ∀ a b c : ℝ, a + b + c ≥ 3 * a * b * c → a ^ 2 + b ^ 2 + c ^ 2 ≥ 3 * a * b * c := by
  sorry

end OMA.S_mse_583037
