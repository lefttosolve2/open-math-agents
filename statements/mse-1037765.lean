import Mathlib

/-!
# 2(a^3+b^3+c^3) > a^2(b+c)+b^2(c+a)+c^2(a+b) > 6abc

The question asks: if `a, b, c` are positive reals, not all equal, prove `2(a^3+b^3+c^3) > a^2(b+c) + b^2(c+a) + c^2(a+b) > 6abc`.
Formalized here with "not all equal" as `¬ (a = b ∧ b = c)`.

Source: https://math.stackexchange.com/questions/1037765
-/

namespace OMA.S_mse_1037765

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ¬ (a = b ∧ b = c) → a ^ 2 * (b + c) + b ^ 2 * (c + a) + c ^ 2 * (a + b) < 2 * (a ^ 3 + b ^ 3 + c ^ 3) ∧ 6 * a * b * c < a ^ 2 * (b + c) + b ^ 2 * (c + a) + c ^ 2 * (a + b) := by
  sorry

end OMA.S_mse_1037765
