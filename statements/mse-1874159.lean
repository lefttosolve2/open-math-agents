import Mathlib

/-!
# If Σ aᵢ/(i + 1) = 0 then Σ aᵢxⁱ has a root in (0, 1)

The question (Putnam): for reals `a₀, …, aₙ` with `a₀/1 + a₁/2 + ⋯ + aₙ/(n + 1) = 0`, show that `a₀ + a₁x + ⋯ + aₙxⁿ = 0` has a root in `(0, 1)`. The sequence is given as `a : ℕ → ℝ` (only `a₀, …, aₙ` enter). `F(x) = Σ aᵢxⁱ⁺¹/(i + 1)` has `F(0) = F(1) = 0` and `F′(x) = Σ aᵢxⁱ`, so Rolle's theorem gives the root.

Source: https://math.stackexchange.com/questions/1874159
-/

namespace OMA.S_mse_1874159

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ), ∑ i ∈ Finset.range (n + 1), a i / (i + 1) = 0 → ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∑ i ∈ Finset.range (n + 1), a i * x ^ i = 0 := by
  sorry

end OMA.S_mse_1874159
