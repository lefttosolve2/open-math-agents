import OMAStatements.S_mo_138630

namespace OMA.P_mo_138630

theorem solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have hne1 : 1 - u ≠ 0 := by linarith
  constructor
  · field_simp [hu.ne', hne1]
    ring
  · field_simp [hu.ne', hne1]
    ring

end OMA.P_mo_138630

theorem OMA.solution : type_of% @OMA.S_mo_138630.main :=
  OMA.P_mo_138630.solution
