import Mathlib

/-!
# Squaring keeps the last n digits: a_1 = 5, a_{n+1} = a_n^2

The question asks: with `a_1 = 5` and `a_{n+1} = a_n^2`, prove that the last `n` digits of `a_{n+1}` are the same as the last `n` digits of `a_n`.
Formalized here as `a_{n+1} ≡ a_n (mod 10^n)` for every `n ≥ 1`, stated with `%`.

Source: https://math.stackexchange.com/questions/490025
-/

namespace OMA.S_mse_490025

theorem main : ∀ a : ℕ → ℕ, a 1 = 5 → (∀ n, 1 ≤ n → a (n + 1) = a n ^ 2) → ∀ n, 1 ≤ n → a (n + 1) % 10 ^ n = a n % 10 ^ n := by
  sorry

end OMA.S_mse_490025
