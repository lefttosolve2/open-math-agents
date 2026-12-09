import Mathlib

/-!
# x₁ = √2, x_{n+1} = √(2xₙ): √2 ≤ xₙ ≤ 2 and xₙ ≤ x_{n+1}

The question: let `x₁ = √2` and `x_{n+1} = √(2xₙ)`. Prove by induction (i) `√2 ≤ xₙ ≤ 2` for all `n ≥ 1`, and (ii) `xₙ ≤ x_{n+1}` for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2583526
-/

namespace OMA.S_mse_2583526

theorem main : ∀ x : ℕ → ℝ, x 1 = Real.sqrt 2 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = Real.sqrt (2 * x n)) → (∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n ∧ x n ≤ 2) ∧ (∀ n : ℕ, 1 ≤ n → x n ≤ x (n + 1)) := by
  sorry

end OMA.S_mse_2583526
