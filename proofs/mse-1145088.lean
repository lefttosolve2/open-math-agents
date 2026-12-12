import OMAStatements.S_mse_1145088
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1145088.main := by
  intro A h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, h]
