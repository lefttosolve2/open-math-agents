import Mathlib

/-!
# 1/a + 1/b - 1/c < 1/(abc) when a^2 + b^2 + c^2 = 5/3

The question asks: for `a, b, c > 0` with `a^2 + b^2 + c^2 = 5/3`, prove `1/a + 1/b - 1/c < 1/(abc)`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/538234
-/

namespace OMA.S_mse_538234

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 + c ^ 2 = 5 / 3 → 1 / a + 1 / b - 1 / c < 1 / (a * b * c) := by
  sorry

end OMA.S_mse_538234
