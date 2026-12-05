import Mathlib

/-!
# ax + by = 1 implies 1/(x^2 + y^2) ≤ a^2 + b^2

The question asks to show that for positive reals `x, y, a, b`, `ax + by = 1` implies `1/(x^2 + y^2) ≤ a^2 + b^2`.
Formalized here: the implication for positive real `a, b, x, y`.

Source: https://math.stackexchange.com/questions/1523157
-/

namespace OMA.S_mse_1523157

theorem main : ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y → a * x + b * y = 1 → 1 / (x ^ 2 + y ^ 2) ≤ a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_1523157
