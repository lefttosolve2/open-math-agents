import Mathlib

/-!
# A 4 × 4 integer matrix with odd determinant is invertible

The question: show that the real matrix `[[1235, 2344, 1234, 1990], [2124, 4123, 1990, 3026], [1230, 1234, 9095, 1230], [1262, 2312, 2324, 3907]]` is invertible, more elegantly than by computing the determinant. Stated as: its determinant is nonzero. Modulo `2` the matrix is the identity, so its integer determinant is odd, hence nonzero.

Source: https://math.stackexchange.com/questions/175561
-/

namespace OMA.S_mse_175561

theorem main : (!![1235, 2344, 1234, 1990; 2124, 4123, 1990, 3026; 1230, 1234, 9095, 1230; 1262, 2312, 2324, 3907] : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0 := by
  sorry

end OMA.S_mse_175561
