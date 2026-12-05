import OMAStatements.S_mo_284164

open OMA.S_mo_284164

namespace OMA.P_mo_284164

end OMA.P_mo_284164

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [pow_two, Finset.sum_mul_sum]
