import Mathlib

/-!
# a(n) = 3a(n-1) - 2a(n-2) + 1, a(0) = 2, a(1) = 3 gives a(n) = 2^(n+1) - n

The question: solve `a_n = 3a_{n-1} - 2a_{n-2} + 1` for `n ≥ 2`, with `a_0 = 2`, `a_1 = 3`; write `a_n` in terms of `n`. Answer: `a_n = 2^(n+1) - n`.

Source: https://math.stackexchange.com/questions/3461091
-/

namespace OMA.S_mse_3461091

theorem main : ∀ a : ℕ → ℤ, a 0 = 2 → a 1 = 3 → (∀ n : ℕ, 2 ≤ n → a n = 3 * a (n - 1) - 2 * a (n - 2) + 1) → ∀ n : ℕ, a n = 2 ^ (n + 1) - n := by
  sorry

end OMA.S_mse_3461091
