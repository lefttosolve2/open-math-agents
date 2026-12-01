import OMAStatements.S_mo_260058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  intro n k B u v
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro j hj
  ring
