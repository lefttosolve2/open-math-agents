import OMAStatements.S_mo_423769

namespace OMA.P_mo_423769

theorem solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end OMA.P_mo_423769

theorem OMA.solution : type_of% @OMA.S_mo_423769.main :=
  OMA.P_mo_423769.solution
