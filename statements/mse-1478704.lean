import Mathlib

/-!
# a_n < 2^n for a_n = a_{n-1} + a_{n-2} + a_{n-3}, a_1 = 1, a_2 = 2, a_3 = 3

The question asks to prove `a_n < 2^n` for all `n ≥ 1`, where `a_1 = 1`, `a_2 = 2`, `a_3 = 3` and `a_n = a_{n-1} + a_{n-2} + a_{n-3}` for `n ≥ 4`.
Formalized here for `a : ℕ → ℕ`.

Source: https://math.stackexchange.com/questions/1478704
-/

namespace OMA.S_mse_1478704

theorem main : ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 → a 3 = 3 → (∀ n : ℕ, 4 ≤ n → a n = a (n - 1) + a (n - 2) + a (n - 3)) → ∀ n : ℕ, 1 ≤ n → a n < 2 ^ n := by
  sorry

end OMA.S_mse_1478704
