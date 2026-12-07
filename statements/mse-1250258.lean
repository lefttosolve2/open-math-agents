import Mathlib

/-!
# 3ⁿ < n! for n ≥ 7

The question: prove `3ⁿ < n!` for `n ≥ 7`. At `n = 7`, `2187 < 5040`; each step multiplies the left side by `3` and the right side by `n + 1 ≥ 8`.

Source: https://math.stackexchange.com/questions/1250258
-/

namespace OMA.S_mse_1250258

theorem main : ∀ n : ℕ, 7 ≤ n → 3 ^ n < Nat.factorial n := by
  sorry

end OMA.S_mse_1250258
