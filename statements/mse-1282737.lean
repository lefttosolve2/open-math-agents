import Mathlib

/-!
# x² is continuous at 2 (ε–δ)

The question: prove `f(x) = x²` is continuous at `x₀ = 2` using the `ε`–`δ` definition. Take `δ = min(1, ε/5)`: then `|x + 2| < 5` and `|x² − 4| = |x − 2|·|x + 2| < (ε/5)·5 = ε`.

Source: https://math.stackexchange.com/questions/1282737
-/

namespace OMA.S_mse_1282737

theorem main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 2| < δ → |x ^ 2 - 4| < ε := by
  sorry

end OMA.S_mse_1282737
