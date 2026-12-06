import Mathlib

/-!
# If ∑ aₖ/(k+1) = 0, then ∑ aₖ xᵏ = 0 has a real root

The question: given `a₀/1 + a₁/2 + ⋯ + aₙ/(n+1) = 0`, prove that `a₀ + a₁x + ⋯ + aₙxⁿ = 0` has at least one real solution. Rolle's theorem on `[0, 1]` applied to `F(x) = ∑ aₖ x^{k+1}/(k+1)`, which has `F(0) = F(1) = 0` and `F'(x) = ∑ aₖ xᵏ`.

Source: https://math.stackexchange.com/questions/2497775
-/

namespace OMA.S_mse_2497775

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ), ∑ k ∈ Finset.range (n + 1), a k / ((k : ℝ) + 1) = 0 → ∃ x : ℝ, ∑ k ∈ Finset.range (n + 1), a k * x ^ k = 0 := by
  sorry

end OMA.S_mse_2497775
