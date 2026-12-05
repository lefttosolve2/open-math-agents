import OMAStatements.S_mo_215919

namespace OMA.P_mo_215919

theorem solution : type_of% @OMA.S_mo_215919.main := by
  refine ⟨by norm_num, fun a ha => ?_⟩
  interval_cases a <;> decide

end OMA.P_mo_215919

theorem OMA.solution : type_of% @OMA.S_mo_215919.main :=
  OMA.P_mo_215919.solution
