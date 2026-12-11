import Mathlib

/-!
# a/(a+1) + b/(b+1) + c/(c+1) = 1 with a, b, c > 0 implies abc ≤ 1/8

The question: positive reals `a, b, c` satisfy `a/(a+1) + b/(b+1) + c/(c+1) = 1`; show `abc ≤ 1/8`.

Source: https://math.stackexchange.com/questions/4455735
-/

namespace OMA.S_mse_4455735

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / (a + 1) + b / (b + 1) + c / (c + 1) = 1 → a * b * c ≤ 1 / 8 := by
  sorry

end OMA.S_mse_4455735
