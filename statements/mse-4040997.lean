import Mathlib

/-!
# a(n) = a(n-3) + a(n-2) + a(n-1), a(1) = a(2) = a(3) = 1 gives a(n) < 2^n

The question: the sequence `a(n) = a(n-3) + a(n-2) + a(n-1)` for `n ≥ 4`, with `a(1) = a(2) = a(3) = 1`, satisfies `a(n) < 2^n` for every positive integer `n`.

Source: https://math.stackexchange.com/questions/4040997
-/

namespace OMA.S_mse_4040997

theorem main : ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 1 → a 3 = 1 → (∀ n : ℕ, 4 ≤ n → a n = a (n - 3) + a (n - 2) + a (n - 1)) → ∀ n : ℕ, 1 ≤ n → a n < 2 ^ n := by
  sorry

end OMA.S_mse_4040997
