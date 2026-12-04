import OMAStatements.S_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  simp only [sub_mul, mul_sub, hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    smul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring
