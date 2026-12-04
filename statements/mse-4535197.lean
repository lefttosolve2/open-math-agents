import Mathlib

/-!
# Real solutions of x^10 − x^8 + 8x^6 − 24x^4 + 32x^2 − 48 = 0

The question asks to find all real solutions of `x^10 - x^8 + 8x^6 - 24x^4 + 32x^2 - 48 = 0`.
Formalized here with the answer: the real solutions are exactly `x = √2` and `x = -√2`.

Source: https://math.stackexchange.com/questions/4535197
-/

namespace OMA.S_mse_4535197

theorem main : ∀ x : ℝ, x ^ 10 - x ^ 8 + 8 * x ^ 6 - 24 * x ^ 4 + 32 * x ^ 2 - 48 = 0 ↔ x = Real.sqrt 2 ∨ x = -Real.sqrt 2 := by
  sorry

end OMA.S_mse_4535197
