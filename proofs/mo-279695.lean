import OMAStatements.S_mo_279695

namespace OMA.P_mo_279695

theorem solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  dsimp only
  field_simp [h1, h2]
  ring

end OMA.P_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main :=
  OMA.P_mo_279695.solution
