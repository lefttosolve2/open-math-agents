import Mathlib

/-!
# a(n) = 2a(n-1) + 4a(n-2), a(1) = 2, a(2) = 8: 2^n divides a(n)

The question: with `a_n = 2a_{n-1} + 4a_{n-2}` (for `n ≥ 3`), `a_1 = 2`, `a_2 = 8`, prove by strong induction that `2^n` divides `a_n` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/744871
-/

namespace OMA.S_mse_744871

theorem main : ∀ a : ℕ → ℤ, a 1 = 2 → a 2 = 8 → (∀ n : ℕ, 3 ≤ n → a n = 2 * a (n - 1) + 4 * a (n - 2)) → ∀ n : ℕ, 1 ≤ n → 2 ^ n ∣ a n := by
  sorry

end OMA.S_mse_744871
