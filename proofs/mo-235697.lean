import OMAStatements.S_mo_235697

namespace OMA.P_mo_235697

theorem solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, fun c r h1 h2 => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [abs_le] at h1 h2
  linarith

end OMA.P_mo_235697

theorem OMA.solution : type_of% @OMA.S_mo_235697.main :=
  OMA.P_mo_235697.solution
