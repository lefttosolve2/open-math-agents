import Mathlib

/-!
# If x + y + z = 0, then x²/(2x² + yz) + y²/(2y² + zx) + z²/(2z² + xy) = 1

The question: if `x + y + z = 0`, prove `x²/(2x² + yz) + y²/(2y² + zx) + z²/(2z² + xy) = 1`. Stated for real numbers with the three denominators nonzero, so that every term is defined. Substituting `z = −x − y` and clearing denominators gives a polynomial identity.

Source: https://math.stackexchange.com/questions/1741901
-/

namespace OMA.S_mse_1741901

theorem main : ∀ x y z : ℝ, x + y + z = 0 → 2 * x ^ 2 + y * z ≠ 0 → 2 * y ^ 2 + z * x ≠ 0 → 2 * z ^ 2 + x * y ≠ 0 → x ^ 2 / (2 * x ^ 2 + y * z) + y ^ 2 / (2 * y ^ 2 + z * x) + z ^ 2 / (2 * z ^ 2 + x * y) = 1 := by
  sorry

end OMA.S_mse_1741901
