import OMAStatements.S_mo_376719

open OMA.S_mo_376719

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have h : bracket E F = H := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, F, H]
  simp [h, eta, bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, E, F, H]
