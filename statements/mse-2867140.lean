import Mathlib

/-!
# 1/3 has no finite decimal representation

The question: prove that `1/3` has no finite decimal representation, and check a proof. A finite decimal is read as a fraction `b/10ⁿ` with `b, n` natural numbers. `b/10ⁿ = 1/3` gives `3b = 10ⁿ`, so the prime `3` divides `10ⁿ` and hence `10`, which it does not.

Source: https://math.stackexchange.com/questions/2867140
-/

namespace OMA.S_mse_2867140

theorem main : ¬ ∃ n b : ℕ, (b : ℚ) / 10 ^ n = 1 / 3 := by
  sorry

end OMA.S_mse_2867140
