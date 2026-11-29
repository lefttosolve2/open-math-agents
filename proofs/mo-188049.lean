import OMAStatements.S_mo_188049
import Mathlib

open OMA.S_mo_188049 in
theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  have h := Real.sin_sq_add_cos_sq a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]
