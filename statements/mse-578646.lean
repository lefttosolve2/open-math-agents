import Mathlib

/-!
# lim_{x→3} 1/(x+1) = 1/4 by ε-δ

The question: prove `lim_{x→3} 1/(x+1) = 1/4` using the ε-δ definition of a limit. Stated in ε-δ form. Take `δ = min(1, 12ε)`: for `|x − 3| < 1`, `x + 1 > 3`, so `|1/(x+1) − 1/4| = |x − 3|/(4(x+1)) < |x − 3|/12 < ε`.

Source: https://math.stackexchange.com/questions/578646
-/

namespace OMA.S_mse_578646

theorem main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 3| < δ → |1 / (x + 1) - 1 / 4| < ε := by
  sorry

end OMA.S_mse_578646
