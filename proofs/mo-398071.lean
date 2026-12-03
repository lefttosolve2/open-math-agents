import OMAStatements.S_mo_398071

namespace OMA.P_mo_398071

theorem solution : type_of% @OMA.S_mo_398071.main := by
  intro m n
  funext z
  rw [← Circle.coe_mul, zpow_add]

end OMA.P_mo_398071

theorem OMA.solution : type_of% @OMA.S_mo_398071.main :=
  OMA.P_mo_398071.solution
