import OMAStatements.S_mse_2625217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2625217.main := by
  intro A B C
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
