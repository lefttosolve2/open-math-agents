import Mathlib

/-!
# a + b√2 is irrational for nonzero rationals a, b

The question asks: for non-zero rational numbers `a` and `b`, show that `a + b√2` is not a rational number.

Source: https://math.stackexchange.com/questions/453848
-/

namespace OMA.S_mse_453848

theorem main : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → Irrational ((a : ℝ) + (b : ℝ) * √2) := by
  sorry

end OMA.S_mse_453848
