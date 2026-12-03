import OMAStatements.S_mo_141603

namespace OMA.P_mo_141603

open OMA.S_mo_141603

theorem solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨by unfold F; fun_prop, by simp [F], by simp [F, Complex.sin_two_pi], zero_ne_one⟩

end OMA.P_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main :=
  OMA.P_mo_141603.solution
