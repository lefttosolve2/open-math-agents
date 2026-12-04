import Mathlib

/-!
# a_1 = 1, a_2 = 2 and a_{n+1} + a_{n-1} = 2n/(a_n - a_{n-1}) give a_n = n

The question asks: with `a_1 = 1`, `a_2 = 2` and `a_{n+1} + a_{n-1} = 2n/(a_n - a_{n-1})` for `n ≥ 2`, show `a_n = n`.
Formalized here for `a : ℕ → ℝ`, the conclusion for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1692527
-/

namespace OMA.S_mse_1692527

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 2 → (∀ n, 2 ≤ n → a (n + 1) + a (n - 1) = 2 * (n : ℝ) / (a n - a (n - 1))) → ∀ n, 1 ≤ n → a n = n := by
  sorry

end OMA.S_mse_1692527
