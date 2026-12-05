import OMAStatements.S_mo_128108

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_smul_comm, sub_smul, smul_sub]
  simp only [mul_comm c a, mul_comm d b, mul_comm c b, mul_comm d a]
  abel
