import Mathlib

/-!
# a/(a+1) + b/(b+1) + c/(c+1) + 1/(a+b+c+1) ≥ 1

The question: for positive reals `a, b, c`, prove `a/(a+1) + b/(b+1) + c/(c+1) + 1/(a+b+c+1) ≥ 1`.

Source: https://math.stackexchange.com/questions/120481
-/

namespace OMA.S_mse_120481

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 ≤ a / (a + 1) + b / (b + 1) + c / (c + 1) + 1 / (a + b + c + 1) := by
  sorry

end OMA.S_mse_120481
