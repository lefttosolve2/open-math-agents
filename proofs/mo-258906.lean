import OMAStatements.S_mo_258906

namespace OMA.P_mo_258906

theorem solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  simp [map_mul, hid]

end OMA.P_mo_258906

theorem OMA.solution : type_of% @OMA.S_mo_258906.main :=
  OMA.P_mo_258906.solution
