import Mathlib

/-!
# For integers, x³ + x = y³ + y implies x = y

The question: prove that for all integers `x, y`, `x³ + x = y³ + y` implies `x = y`. `x³ + x − y³ − y = (x − y)(x² + xy + y² + 1)` and the second factor is positive.

Source: https://math.stackexchange.com/questions/172261
-/

namespace OMA.S_mse_172261

theorem main : ∀ x y : ℤ, x ^ 3 + x = y ^ 3 + y → x = y := by
  sorry

end OMA.S_mse_172261
