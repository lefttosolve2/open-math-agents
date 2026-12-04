import OMAStatements.S_mo_437164

namespace OMA.P_mo_437164

open OMA.S_mo_437164

theorem solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  obtain ⟨N, hN, S, hS, hN_nil, hS_ss, hf⟩ := f.exists_isNilpotent_isSemisimple
  exact ⟨N, hN, S, hS, hN_nil, hS_ss, hf⟩

end OMA.P_mo_437164

theorem OMA.solution : type_of% @OMA.S_mo_437164.main :=
  OMA.P_mo_437164.solution
