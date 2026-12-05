import Mathlib

/-!
# bc/(b+c) + ac/(a+c) + ab/(a+b) ≤ (a+b+c)/2

The question asks to prove `bc/(b + c) + ac/(a + c) + ab/(a + b) ≤ (a + b + c)/2`. Stated for positive reals `a, b, c` (the question takes them positive so that every denominator is nonzero).

Source: https://math.stackexchange.com/questions/1745413
-/

namespace OMA.S_mse_1745413

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → b * c / (b + c) + a * c / (a + c) + a * b / (a + b) ≤ (a + b + c) / 2 := by
  sorry

end OMA.S_mse_1745413
