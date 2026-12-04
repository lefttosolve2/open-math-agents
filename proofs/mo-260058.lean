import OMAStatements.S_mo_260058
import Mathlib

-- trace (M * v u^T) = sum_i sum_j M i j * v j * u i, for M = B^k.

theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  intro n k B u v
  generalize B ^ k = M
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
