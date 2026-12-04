import Mathlib

/-!
# 7x^3 + 2 = y^3 has no integer solutions

The question asks to show that `7x^3 + 2 = y^3` has no solutions in integers `x` and `y`.
Formalized here for all integers `x, y`.

Source: https://math.stackexchange.com/questions/1289564
-/

namespace OMA.S_mse_1289564

theorem main : ∀ x y : ℤ, 7 * x ^ 3 + 2 ≠ y ^ 3 := by
  sorry

end OMA.S_mse_1289564
