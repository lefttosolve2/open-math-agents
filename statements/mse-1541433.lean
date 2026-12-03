import Mathlib

/-!
# a_n = 2a_{n-1}+1 gives a_n+1 = 2^n(a_0+1)

The question asks: to prove `a_n + 1 = 2^n (a_0 + 1)` when `a_n = 2 a_{n-1} + 1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1541433
-/

namespace OMA.S_mse_1541433

theorem main : ∀ a : ℕ → ℤ, (∀ n, a (n + 1) = 2 * a n + 1) → ∀ n, a n + 1 = 2 ^ n * (a 0 + 1) := by
  sorry

end OMA.S_mse_1541433
