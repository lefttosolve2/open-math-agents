import Mathlib

/-!
# a/(a^2+3) + b/(b^2+3) <= 1/2 for a, b > 0 with ab = 1

The question asks: let `a > 0`, `b > 0` and `ab = 1`; prove that `a/(a^2+3) + b/(b^2+3) ≤ 1/2`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/191431
-/

namespace OMA.S_mse_191431

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 → a / (a ^ 2 + 3) + b / (b ^ 2 + 3) ≤ 1 / 2 := by
  sorry

end OMA.S_mse_191431
