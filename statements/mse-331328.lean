import Mathlib

/-!
# xᵀAx = 0 for all x does not force A = 0

The question: prove or disprove: if `xᵀAx = 0` for all `x`, then `A = 0`. It is false; the `2 × 2` real matrix `[[0, 1], [−1, 0]]` is a counterexample, so the claim already fails for `2 × 2` real matrices, which is what is formalized.

Source: https://math.stackexchange.com/questions/331328
-/

namespace OMA.S_mse_331328

theorem main : ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ x : Fin 2 → ℝ, dotProduct x (A.mulVec x) = 0) → A = 0 := by
  sorry

end OMA.S_mse_331328
