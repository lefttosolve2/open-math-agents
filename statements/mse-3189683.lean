import Mathlib

/-!
# x_0 = 1, x_{n+1} = 1 + 1/x_n: |φ - x_n| ≤ 1/φ^(n+1) and x_n → φ

The question asks to show that for `x_0 = 1`, `x_{n+1} = 1 + 1/x_n`, one has `|φ - x_n| ≤ 1/φ^(n+1)` for every `n`, so that `x_n → φ`, where `φ = (1 + √5)/2`.
Formalized here as both the bound for every `n` and the convergence `x_n → φ`.

Source: https://math.stackexchange.com/questions/3189683
-/

namespace OMA.S_mse_3189683

theorem main : ∀ x : ℕ → ℝ, x 0 = 1 → (∀ n, x (n + 1) = 1 + 1 / x n) → (∀ n, |(1 + Real.sqrt 5) / 2 - x n| ≤ 1 / ((1 + Real.sqrt 5) / 2) ^ (n + 1)) ∧ Filter.Tendsto x Filter.atTop (nhds ((1 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_mse_3189683
