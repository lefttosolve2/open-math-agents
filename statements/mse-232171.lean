import Mathlib

/-!
# 1/a^3 + 1/b^3 + 1/c^3 >= 3 when a + b + c = 3abc

The question asks to prove `1/a^3 + 1/b^3 + 1/c^3 ≥ 3` where `a + b + c = 3abc` and `a, b, c > 0`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/232171
-/

namespace OMA.S_mse_232171

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 3 * a * b * c → 3 ≤ 1 / a ^ 3 + 1 / b ^ 3 + 1 / c ^ 3 := by
  sorry

end OMA.S_mse_232171
