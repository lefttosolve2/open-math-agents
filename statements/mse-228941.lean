import Mathlib

/-!
# x² + 3y = y² + 3z = z² + 3x = −2 forces x = y = z

The question: for the real system `x² + 3y = −2`, `y² + 3z = −2`, `z² + 3x = −2`, show that `x`, `y` and `z` are equal. All three are negative, and the differences satisfy `(x − y)(x + y) = 3(z − y)` and its cyclic shifts, which rules out any strict order.

Source: https://math.stackexchange.com/questions/228941
-/

namespace OMA.S_mse_228941

theorem main : ∀ x y z : ℝ, x ^ 2 + 3 * y = -2 → y ^ 2 + 3 * z = -2 → z ^ 2 + 3 * x = -2 → x = y ∧ y = z := by
  sorry

end OMA.S_mse_228941
