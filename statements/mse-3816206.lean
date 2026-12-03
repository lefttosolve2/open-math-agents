import Mathlib

/-!
# x^8 - x^5 + x^2 - x + 1 has no real roots

The question asks for the number of real roots of `x^8 - x^5 + x^2 - x + 1 = 0` (none).
Formalized here: the polynomial value is never `0` for real `x`.

Source: https://math.stackexchange.com/questions/3816206
-/

namespace OMA.S_mse_3816206

theorem main : ∀ x : ℝ, x ^ 8 - x ^ 5 + x ^ 2 - x + 1 ≠ 0 := by
  sorry

end OMA.S_mse_3816206
