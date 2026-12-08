import Mathlib

/-!
# No 20-digit perfect square starts with eleven 1s

The question: why can a 20-digit number whose first eleven digits are `1` not be a perfect square? Such numbers are exactly those in `[11111111111·10⁹, 11111111112·10⁹)`. Since `3333333333² = 11111111108888888889` is below this interval and `3333333334² = 11111111115555555556` is above it, no square lies in it.

Source: https://math.stackexchange.com/questions/2336627
-/

namespace OMA.S_mse_2336627

theorem main : ∀ n : ℕ, ¬ (11111111111 * 10 ^ 9 ≤ n ^ 2 ∧ n ^ 2 < 11111111112 * 10 ^ 9) := by
  sorry

end OMA.S_mse_2336627
