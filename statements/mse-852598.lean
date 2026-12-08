import Mathlib

/-!
# With n = 51! + 1, none of n + 1, n + 2, …, n + 50 is prime

The question: if `n = 51! + 1`, find the number of primes among `n + 1, n + 2, …, n + 50`. There are none: `n + k = 51! + (k + 1)` is divisible by `k + 1`, which lies between `2` and `51` and is smaller than `n + k`. Stated as: no `51! + 1 + k` with `1 ≤ k ≤ 50` is prime, so the count is `0`.

Source: https://math.stackexchange.com/questions/852598
-/

namespace OMA.S_mse_852598

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 50 → ¬ Nat.Prime (Nat.factorial 51 + 1 + k) := by
  sorry

end OMA.S_mse_852598
