import Mathlib

/-!
# f(1) = 1, f(2) = 7, f(n) = 7f(n − 1) − 12f(n − 2) gives f(n) = 4ⁿ − 3ⁿ

The question: find the closed form of `f` with `f(1) = 1`, `f(2) = 7` and `f(n) = 7f(n − 1) − 12f(n − 2)` for `n ≥ 3`. It is `f(n) = 4ⁿ − 3ⁿ` for `n ≥ 1` (the characteristic roots are `3` and `4`). Stated for `f : ℕ → ℤ`; the value `f(0)` is unconstrained and not claimed.

Source: https://math.stackexchange.com/questions/3292475
-/

namespace OMA.S_mse_3292475

theorem main : ∀ f : ℕ → ℤ, f 1 = 1 → f 2 = 7 → (∀ n : ℕ, 3 ≤ n → f n = 7 * f (n - 1) - 12 * f (n - 2)) → ∀ n : ℕ, 1 ≤ n → f n = 4 ^ n - 3 ^ n := by
  sorry

end OMA.S_mse_3292475
