import Mathlib

/-!
# The equation 6x^4 - 7x + 1 = 0 has at most 2 real roots

The question asks to show that `6x^4 - 7x + 1 = 0` has at most 2 real roots.
Formalized here: among any three real roots, two are equal.

Source: https://math.stackexchange.com/questions/1989347
-/

namespace OMA.S_mse_1989347

theorem main : ∀ x y z : ℝ, 6 * x ^ 4 - 7 * x + 1 = 0 → 6 * y ^ 4 - 7 * y + 1 = 0 → 6 * z ^ 4 - 7 * z + 1 = 0 → x = y ∨ y = z ∨ x = z := by
  sorry

end OMA.S_mse_1989347
