import Mathlib

/-!
# If a + b = a/b + b/a for positive integers then a² + b² = 2

The question asks: positive integers `a` and `b` satisfy `a + b = a/b + b/a`; what is `a² + b²`? The answer is `2`.
Formalized here for naturals `a, b > 0`, with the equation read in the reals.

Source: https://math.stackexchange.com/questions/1912782
-/

namespace OMA.S_mse_1912782

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → (a : ℝ) + b = a / b + b / a → a ^ 2 + b ^ 2 = 2 := by
  sorry

end OMA.S_mse_1912782
