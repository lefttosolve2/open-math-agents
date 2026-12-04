import Mathlib

/-!
# a^n + b^n is not prime when n is not a power of 2

The question asks: for positive integers `a, b, n` with `a + b > 2` and `n` not a power of 2, prove that `a^n + b^n` is not prime.
Formalized here over the naturals, with "not a power of 2" as `¬ ∃ k, n = 2^k`.

Source: https://math.stackexchange.com/questions/2916240
-/

namespace OMA.S_mse_2916240

theorem main : ∀ a b n : ℕ, 0 < a → 0 < b → 0 < n → 2 < a + b → (¬ ∃ k : ℕ, n = 2 ^ k) → ¬ (a ^ n + b ^ n).Prime := by
  sorry

end OMA.S_mse_2916240
