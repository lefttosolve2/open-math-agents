import Mathlib

/-!
# a_n = a_{n-1} - a_{n-2} + a_{n-3} + 2(2n-3) with a_1, a_2, a_3 = 1, 4, 9 gives n^2

The question asks to prove `a_n = n²` for all `n ∈ ℕ` when `a_1 = 1`, `a_2 = 4`, `a_3 = 9` and `a_n = a_{n-1} - a_{n-2} + a_{n-3} + 2(2n-3)` for `n > 3`.
Formalized here for an integer sequence: `a_n = n²` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2534587
-/

namespace OMA.S_mse_2534587

theorem main : ∀ a : ℕ → ℤ, a 1 = 1 → a 2 = 4 → a 3 = 9 → (∀ n : ℕ, 3 < n → a n = a (n - 1) - a (n - 2) + a (n - 3) + 2 * (2 * n - 3)) → ∀ n : ℕ, 1 ≤ n → a n = n ^ 2 := by
  sorry

end OMA.S_mse_2534587
