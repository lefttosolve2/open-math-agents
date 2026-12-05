import Mathlib

/-!
# No primes among 2016! + 2, ..., 2016! + 2016

The question asks, for `n = 2016! + 1`, for the number of primes among `n + 1, n + 2, …, n + 2015`. The answer is zero: `n + k = 2016! + (k + 1)` is divisible by `k + 1`.

Source: https://math.stackexchange.com/questions/2009958
-/

namespace OMA.S_mse_2009958

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 2015 → ¬ (Nat.factorial 2016 + 1 + k).Prime := by
  sorry

end OMA.S_mse_2009958
