import Mathlib

/-!
# |x^3 y^3 / (9x^4 + y^4)| <= (x^2 + y^2)/6

The question asks to prove `|x^3 y^3 / (9x^4 + y^4)| ≤ (x^2 + y^2)/6`.
Formalized here for real `x, y` not both zero, where the quotient is defined.

Source: https://math.stackexchange.com/questions/3512104
-/

namespace OMA.S_mse_3512104

theorem main : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → |x ^ 3 * y ^ 3 / (9 * x ^ 4 + y ^ 4)| ≤ (x ^ 2 + y ^ 2) / 6 := by
  sorry

end OMA.S_mse_3512104
