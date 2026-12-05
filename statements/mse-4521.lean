import Mathlib

/-!
# arccos((1 − x²)/(1 + x²)) = 2 arctan x for x ≥ 0

The question: prove that `arccos((1 − x²)/(1 + x²)) = 2 arctan x` for `x ≥ 0`. The proof computes `cos(2 arctan x)` and uses that `2 arctan x` lies in `[0, π]`.

Source: https://math.stackexchange.com/questions/4521
-/

namespace OMA.S_mse_4521

theorem main : ∀ x : ℝ, 0 ≤ x → Real.arccos ((1 - x ^ 2) / (1 + x ^ 2)) = 2 * Real.arctan x := by
  sorry

end OMA.S_mse_4521
