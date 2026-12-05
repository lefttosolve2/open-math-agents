import Mathlib

/-!
# 1/lcm(a, b) = x/a + y/b for some integers x, y

The question asks to prove that if `a` and `b` are positive integers, then there exist integers `x` and `y` such that `1/lcm(a, b) = x/a + y/b`.

Source: https://math.stackexchange.com/questions/941152
-/

namespace OMA.S_mse_941152

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → ∃ x y : ℤ, (1 : ℚ) / (Nat.lcm a b : ℚ) = (x : ℚ) / a + (y : ℚ) / b := by
  sorry

end OMA.S_mse_941152
