import OMAStatements.S_mse_1494369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1494369.main := by
  intro a b c d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
