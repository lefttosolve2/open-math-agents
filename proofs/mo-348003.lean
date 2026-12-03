import OMAStatements.S_mo_348003

namespace OMA.P_mo_348003

theorem solution : type_of% @OMA.S_mo_348003.main := by
  refine ⟨by norm_num, fun m => ?_⟩
  simp [zero_pow (Nat.succ_ne_zero _)]

end OMA.P_mo_348003

theorem OMA.solution : type_of% @OMA.S_mo_348003.main :=
  OMA.P_mo_348003.solution
