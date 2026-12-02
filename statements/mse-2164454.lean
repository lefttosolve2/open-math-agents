import Mathlib

/-!
# Explicit formula for a_n = (n/2) a_{n-1}, a_0 = 1

The question asks for an explicit formula for the recurrence `a_n = (n/2) a_{n-1}` with `a_0 = 1`.
Formalized here: if `a 0 = 1` and `a (n+1) = (n+1)/2 * a n` for all `n`, then `a n = n! / 2 ^ n` (rational values).

Source: https://math.stackexchange.com/questions/2164454
-/

namespace OMA.S_mse_2164454

theorem main : ∀ a : ℕ → ℚ, a 0 = 1 → (∀ n : ℕ, a (n + 1) = ((n : ℚ) + 1) / 2 * a n) → ∀ n : ℕ, a n = (Nat.factorial n : ℚ) / 2 ^ n := by
  sorry

end OMA.S_mse_2164454
