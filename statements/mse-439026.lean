import Mathlib

/-!
# n^k < 2^n for all large n

The question: for an integer `k ≥ 2`, prove there is `N` with `n^k < 2^n` for all `n ≥ N`.

Source: https://math.stackexchange.com/questions/439026
-/

namespace OMA.S_mse_439026

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k < 2 ^ n := by
  sorry

end OMA.S_mse_439026
