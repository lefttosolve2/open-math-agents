import OMAStatements.S_mo_273748

namespace OMA.P_mo_273748

open OMA.S_mo_273748

theorem solution : type_of% @OMA.S_mo_273748.main := by
  intro G _ _
  exact AddCommGroup.equiv_directSum_zmod_of_finite G

end OMA.P_mo_273748

theorem OMA.solution : type_of% @OMA.S_mo_273748.main :=
  OMA.P_mo_273748.solution
