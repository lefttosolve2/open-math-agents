import Mathlib

/-!
# 3/(abc) ≥ a + b + c implies 1/a + 1/b + 1/c ≥ a + b + c

The question: for positive `a, b, c` with `3/(abc) ≥ a + b + c`, prove `1/a + 1/b + 1/c ≥ a + b + c`.

Source: https://math.stackexchange.com/questions/2429512
-/

namespace OMA.S_mse_2429512

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 3 / (a * b * c) ≥ a + b + c → 1 / a + 1 / b + 1 / c ≥ a + b + c := by
  sorry

end OMA.S_mse_2429512
