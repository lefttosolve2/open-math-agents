import OMAStatements.S_mo_128108

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_sub, sub_smul, mul_smul_comm, smul_mul_assoc]
  module
