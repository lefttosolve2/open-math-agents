import Mathlib

/-!
# A 2 × 2 matrix with A² = A need not be 0 or I

The question: for a `2 × 2` matrix `A`, prove or disprove that `A² = A` implies `A = 0` or `A = I`. Real entries. It is false: `A = [[1, 0], [0, 0]]` satisfies `A² = A` and is neither.

Source: https://math.stackexchange.com/questions/4454596
-/

namespace OMA.S_mse_4454596

theorem main : ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A * A = A → A = 0 ∨ A = 1 := by
  sorry

end OMA.S_mse_4454596
