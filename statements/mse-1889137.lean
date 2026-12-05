import Mathlib

/-!
# 3x^10 - y^10 = 1991 has no integer solutions

The question asks to prove that `3x^10 - y^10 = 1991` has no integral solutions. Modulo 11 both `x` and `y` must be multiples of 11, and then `11^2` would divide `1991 = 11 · 181`.

Source: https://math.stackexchange.com/questions/1889137
-/

namespace OMA.S_mse_1889137

theorem main : ∀ x y : ℤ, 3 * x ^ 10 - y ^ 10 ≠ 1991 := by
  sorry

end OMA.S_mse_1889137
