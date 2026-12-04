import Mathlib

/-!
# No nonzero integers x, y satisfy x^2 + xy - y^2 = 0

The question asks to show that it is impossible to find non-zero integers `x` and `y` satisfying `x^2 + xy - y^2 = 0`.

Source: https://math.stackexchange.com/questions/220483
-/

namespace OMA.S_mse_220483

theorem main : ¬ ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x ^ 2 + x * y - y ^ 2 = 0 := by
  sorry

end OMA.S_mse_220483
