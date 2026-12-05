import OMAStatements.S_mo_128108

namespace OMA.P_mo_128108

theorem solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, sub_smul, smul_sub, smul_smul]
  rw [mul_comm c a, mul_comm c b, mul_comm d b, mul_comm d a]
  abel

end OMA.P_mo_128108

theorem OMA.solution : type_of% @OMA.S_mo_128108.main :=
  OMA.P_mo_128108.solution
