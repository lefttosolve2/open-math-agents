import OMAStatements.S_mo_376719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  unfold OMA.S_mo_376719.bracket OMA.S_mo_376719.eta
  norm_num [OMA.S_mo_376719.E, OMA.S_mo_376719.F, OMA.S_mo_376719.H,
    Matrix.mul_apply, Fin.sum_univ_two] <;>
    ext i <;> fin_cases i <;> norm_num
