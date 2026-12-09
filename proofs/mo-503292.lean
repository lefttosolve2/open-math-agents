import OMAStatements.S_mo_503292
-- Credit: @lennyRug
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_503292.main := by
  intro n
  simp only [OMA.S_mo_503292.V, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.head_fin_const, smul_eq_mul, map_add, map_mul, map_ofNat, map_one]
  ring
