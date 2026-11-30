import OMAStatements.S_mo_350530
import Mathlib

open OMA.S_mo_350530 in
theorem OMA.solution : type_of% @OMA.S_mo_350530.main := by
  intro θ h
  have hs := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Real.tan_eq_sin_div_cos]
  · field_simp
  · field_simp
    nlinarith [hs]
