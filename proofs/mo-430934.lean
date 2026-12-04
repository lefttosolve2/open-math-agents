import OMAStatements.S_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    simp only [OMA.S_mo_430934.hankel, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · norm_num [OMA.S_mo_430934.hankel, Matrix.det_fin_three, Matrix.cons_val_two]
