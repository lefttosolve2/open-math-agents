import Mathlib

/-!
# x_{n+1} = 12(1+x_n)/(13+x_n) with 0 < x_1 < 3 stays below 3

The question asks to prove `x_n < 3` for the sequence `x_{n+1} = 12(1+x_n)/(13+x_n)` when `x_1` is a positive real less than `3`.
Formalized here for any real sequence with that recurrence for `n ≥ 1`: `x_n < 3` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1096235
-/

namespace OMA.S_mse_1096235

theorem main : ∀ x : ℕ → ℝ, 0 < x 1 → x 1 < 3 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = 12 * (1 + x n) / (13 + x n)) → ∀ n : ℕ, 1 ≤ n → x n < 3 := by
  sorry

end OMA.S_mse_1096235
