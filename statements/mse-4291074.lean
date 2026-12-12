import Mathlib

/-!
# x^4 + 5|x|^3 + 3x^2 + 20|x| + 10 = 0 has no real roots

The question asks for the number of real roots of `x⁴ + 5|x|³ + 3x² + 20|x| + 10 = 0`; the answer is zero.
Formalized here: the expression is never zero for real `x`.

Source: https://math.stackexchange.com/questions/4291074
-/

namespace OMA.S_mse_4291074

theorem main : ∀ x : ℝ, x ^ 4 + 5 * |x| ^ 3 + 3 * x ^ 2 + 20 * |x| + 10 ≠ 0 := by
  sorry

end OMA.S_mse_4291074
