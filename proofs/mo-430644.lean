import OMAStatements.S_mo_430644

namespace OMA.P_mo_430644

theorem solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  ring

end OMA.P_mo_430644

theorem OMA.solution : type_of% @OMA.S_mo_430644.main :=
  OMA.P_mo_430644.solution
