import OMAStatements.S_mse_77929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_77929.main := by
  intro A
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two, sq, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  ring
