import Mathlib

/-!
# There are no positive integers x, y with x^3 + y^3 = 10^3

The question asks to prove that there are no positive integers `x` and `y` such that `x^3 + y^3 = 10^3`.

Source: https://math.stackexchange.com/questions/2230179
-/

namespace OMA.S_mse_2230179

theorem main : ∀ x y : ℕ, 0 < x → 0 < y → x ^ 3 + y ^ 3 ≠ 10 ^ 3 := by
  sorry

end OMA.S_mse_2230179
