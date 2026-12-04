import OMAStatements.S_mse_1347484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1347484.main := by
  intro a b c h
  rw [Matrix.det_fin_two_of] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
