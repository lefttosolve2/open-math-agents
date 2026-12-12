import Mathlib

/-!
# 3x^2 = 13 + 4y^2 has no integer solutions

The question asks to prove that there are no integers `x` and `y` with `3x^2 = 13 + 4y^2`. The proof works modulo 3.

Source: https://math.stackexchange.com/questions/2435185
-/

namespace OMA.S_mse_2435185

theorem main : ∀ x y : ℤ, 3 * x ^ 2 ≠ 13 + 4 * y ^ 2 := by
  sorry

end OMA.S_mse_2435185
