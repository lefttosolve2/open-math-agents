import OMAStatements.S_mo_56144

namespace OMA.P_mo_56144

open OMA.S_mo_56144

theorem solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n

end OMA.P_mo_56144

theorem OMA.solution : type_of% @OMA.S_mo_56144.main :=
  OMA.P_mo_56144.solution
