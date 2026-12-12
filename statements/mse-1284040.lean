import Mathlib

/-!
# a_n = a_{n-1} + 4n - 3 with a_1 = 2 gives a_n = 2n^2 - n + 1

The question asks to prove by induction that if `a_1 = 2` and `a_n = a_{n-1} + 4n - 3`, then `a_n = 2n² - n + 1` for `n ≥ 1`.
Formalized here for any integer sequence `a : ℕ → ℤ` with the recurrence for `n ≥ 2`.

Source: https://math.stackexchange.com/questions/1284040
-/

namespace OMA.S_mse_1284040

theorem main : ∀ a : ℕ → ℤ, a 1 = 2 → (∀ n : ℕ, 2 ≤ n → a n = a (n - 1) + 4 * n - 3) → ∀ n : ℕ, 1 ≤ n → a n = 2 * n ^ 2 - n + 1 := by
  sorry

end OMA.S_mse_1284040
