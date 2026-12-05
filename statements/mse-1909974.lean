import Mathlib

/-!
# For consecutive integers a, b, a² + b² + a²b² is a perfect square

The question asks: if `a` and `b` are consecutive integers, prove that `a² + b² + a²b²` is a perfect square.

Source: https://math.stackexchange.com/questions/1909974
-/

namespace OMA.S_mse_1909974

theorem main : ∀ a b : ℤ, (b = a + 1 ∨ a = b + 1) → ∃ m : ℤ, a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2 = m ^ 2 := by
  sorry

end OMA.S_mse_1909974
