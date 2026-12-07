import Mathlib

/-!
# x₀ = 1/2, xₙ₊₁ = (2xₙ + 5)/6 converges

The question: prove that the sequence `x₀ = 1/2`, `xₙ₊₁ = (2xₙ + 5)/6` converges. By induction `xₙ = 5/4 − (3/4)(1/3)ⁿ`, which tends to `5/4`.

Source: https://math.stackexchange.com/questions/4023524
-/

namespace OMA.S_mse_4023524

theorem main : ∀ x : ℕ → ℝ, x 0 = 1 / 2 → (∀ n, x (n + 1) = (2 * x n + 5) / 6) → ∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_4023524
