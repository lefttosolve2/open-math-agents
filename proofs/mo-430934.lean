import OMAStatements.S_mo_430934

open OMA.S_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    simp [hankel, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  · norm_num [hankel, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]