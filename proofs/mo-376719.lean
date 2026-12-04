import OMAStatements.S_mo_376719
open OMA.S_mo_376719

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [eta, bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]