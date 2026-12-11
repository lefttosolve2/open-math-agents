import Mathlib

/-!
# (a + b + c)(1/a + 1/b + 1/c) > 9 for distinct positive a, b, c

The question asks: given that `a, b, c` are distinct positive real numbers, prove that `(a + b + c)(1/a + 1/b + 1/c) > 9`.

Source: https://math.stackexchange.com/questions/1124812
-/

namespace OMA.S_mse_1124812

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ≠ b → b ≠ c → a ≠ c → (a + b + c) * (1 / a + 1 / b + 1 / c) > 9 := by
  sorry

end OMA.S_mse_1124812
