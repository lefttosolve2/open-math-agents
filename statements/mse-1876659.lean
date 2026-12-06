import Mathlib

/-!
# No real 3×3 matrices A, B have AB − BA = [[1,0,1],[0,1,0],[0,1,1]]

The question: prove there are no real `3 × 3` matrices `A, B` with `AB − BA` equal to the matrix with rows `(1, 0, 1)`, `(0, 1, 0)`, `(0, 1, 1)`. The trace of `AB − BA` is `0`, while the trace of that matrix is `3`.

Source: https://math.stackexchange.com/questions/1876659
-/

namespace OMA.S_mse_1876659

theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B - B * A ≠ (!![1, 0, 1; 0, 1, 0; 0, 1, 1]) := by
  sorry

end OMA.S_mse_1876659
