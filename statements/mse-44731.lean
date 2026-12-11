import Mathlib

/-!
# x₁ = 1, x_{n+1} = (3xₙ + 4)/4 ⟹ xₙ < 4

The question: use induction to show that the sequence defined by `x₁ = 1`, `x_{n+1} = (3xₙ + 4)/4` is bounded above by `4` (that is, `xₙ < 4` for all `n ≥ 1`).

Source: https://math.stackexchange.com/questions/44731
-/

namespace OMA.S_mse_44731

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 → (∀ n, 1 ≤ n → x (n + 1) = (3 * x n + 4) / 4) → ∀ n, 1 ≤ n → x n < 4 := by
  sorry

end OMA.S_mse_44731
