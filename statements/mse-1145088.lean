import Mathlib

/-!
# A strictly upper triangular 4×4 matrix is nilpotent

If `A` is a `4 × 4` strictly upper triangular matrix, then `A^4 = 0`.

Source: https://math.stackexchange.com/questions/1145088
-/

namespace OMA.S_mse_1145088

theorem main : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, j ≤ i → A i j = 0) → A ^ 4 = 0 := by
  sorry

end OMA.S_mse_1145088
