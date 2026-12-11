import Mathlib

/-!
# a(n) = a(n-1) + 2(n-1), a(1) = 2 gives a(n) = n² - n + 2

The question: with `a_n = a_{n-1} + 2(n-1)` for `n ≥ 2` and `a_1 = 2`, show `a_n = n² - n + 2` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1242244
-/

namespace OMA.S_mse_1242244

theorem main : ∀ a : ℕ → ℤ, a 1 = 2 → (∀ n : ℕ, 2 ≤ n → a n = a (n - 1) + 2 * ((n : ℤ) - 1)) → ∀ n : ℕ, 1 ≤ n → a n = (n : ℤ) ^ 2 - n + 2 := by
  sorry

end OMA.S_mse_1242244
