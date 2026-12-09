import Mathlib

/-!
# bc/(b+c) + ca/(c+a) + ab/(a+b) < (a+b+c)/2 unless a = b = c

The question: for positive reals `a, b, c`, not all equal, prove `bc/(b+c) + ca/(c+a) + ab/(a+b) < (a+b+c)/2`.

Source: https://math.stackexchange.com/questions/1026954
-/

namespace OMA.S_mse_1026954

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ¬(a = b ∧ b = c) → b * c / (b + c) + c * a / (c + a) + a * b / (a + b) < (a + b + c) / 2 := by
  sorry

end OMA.S_mse_1026954
