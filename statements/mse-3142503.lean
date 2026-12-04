import Mathlib

/-!
# det(A A^T) = 0 for every 4 x 3 matrix A

The question asks to prove that `det(A A^t) = 0` for every `4 × 3` matrix `A`.
Formalized here for real `4 × 3` matrices.

Source: https://math.stackexchange.com/questions/3142503
-/

namespace OMA.S_mse_3142503

theorem main : ∀ A : Matrix (Fin 4) (Fin 3) ℝ, (A * A.transpose).det = 0 := by
  sorry

end OMA.S_mse_3142503
