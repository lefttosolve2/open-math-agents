import OMAStatements.S_mse_2607192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2607192.main := by
  intro a b c d htr hdet
  have hd : d = -1 - a := by linarith
  subst hd
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> linarith
