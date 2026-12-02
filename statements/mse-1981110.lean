import Mathlib

/-!
# x^4 - 4x^3 + 12x^2 - 24x + 24 is never negative

The question asks to show `P(x) = |P(x)|` for all real `x` where `P(x) = x^4 - 4x^3 + 12x^2 - 24x + 24`.
Formalized here as that equation.

Source: https://math.stackexchange.com/questions/1981110
-/

namespace OMA.S_mse_1981110

theorem main : ∀ x : ℝ, x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x + 24 = |x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x + 24| := by
  sorry

end OMA.S_mse_1981110
