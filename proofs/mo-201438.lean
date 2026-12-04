import OMAStatements.S_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  simp [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hP]
  <;> ring