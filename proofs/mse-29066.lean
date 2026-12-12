import OMAStatements.S_mse_29066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_29066.main := by
  intro R _ A B
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring
