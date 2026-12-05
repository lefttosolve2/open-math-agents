import Mathlib

/-!
# Newton iteration for √2 from x₁ = 1 stays in [1, 3/2]

The question: with `x_1 = 1` and `x_{n+1} = (x_n + 2/x_n)/2`, show `1 ≤ x_n ≤ 3/2` for all `n ≥ 1`. The recurrence is assumed for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/4677188
-/

namespace OMA.S_mse_4677188

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 → (∀ n, 1 ≤ n → x (n + 1) = (x n + 2 / x n) / 2) → ∀ n, 1 ≤ n → 1 ≤ x n ∧ x n ≤ 3 / 2 := by
  sorry

end OMA.S_mse_4677188
