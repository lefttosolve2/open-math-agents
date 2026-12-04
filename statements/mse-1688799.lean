import Mathlib

/-!
# 13^17 is not of the form x^2 + y^5

The question asks to prove that `13¹⁷ ≠ x² + y⁵` for integers `x`, `y`.

Source: https://math.stackexchange.com/questions/1688799
-/

namespace OMA.S_mse_1688799

theorem main : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 5 = 13 ^ 17 := by
  sorry

end OMA.S_mse_1688799
