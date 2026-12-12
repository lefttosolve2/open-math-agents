import Mathlib

/-!
# x^4 + 2ax^3 + x^2 + 2ax + 1 = 0 with two negative roots forces a > 3/4

The question asks to show that if `x^4 + 2ax^3 + x^2 + 2ax + 1 = 0` has at least two real negative roots then `a > 3/4`.
Formalized here for real `a`, reading "two roots" as two distinct negative real roots (counted with multiplicity, `a = 3/4` gives the double root `-1` and the claim fails).

Source: https://math.stackexchange.com/questions/2079944
-/

namespace OMA.S_mse_2079944

theorem main : ∀ a : ℝ, (∃ x y : ℝ, x < 0 ∧ y < 0 ∧ x ≠ y ∧ x ^ 4 + 2 * a * x ^ 3 + x ^ 2 + 2 * a * x + 1 = 0 ∧ y ^ 4 + 2 * a * y ^ 3 + y ^ 2 + 2 * a * y + 1 = 0) → 3 / 4 < a := by
  sorry

end OMA.S_mse_2079944
