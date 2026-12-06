import OMAStatements.S_mo_37968

theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  simp only [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
    Real.norm_eq_abs]
  norm_num
  ring