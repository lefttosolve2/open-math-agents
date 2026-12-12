import Mathlib

/-!
# lim_{x -> 2} 3/(x+1) = 1 via epsilon-delta

The question asks for an epsilon-delta proof that `lim_{x→2} 3/(x+1) = 1`.
Formalized here: for every `ε > 0` there is `δ > 0` such that `|x - 2| < δ` implies `|3/(x+1) - 1| < ε`.

Source: https://math.stackexchange.com/questions/4777295
-/

namespace OMA.S_mse_4777295

theorem main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 2| < δ → |3 / (x + 1) - 1| < ε := by
  sorry

end OMA.S_mse_4777295
