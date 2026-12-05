import OMAStatements.S_mo_382704

namespace OMA.P_mo_382704

theorem solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  ext x
  simp

end OMA.P_mo_382704

theorem OMA.solution : type_of% @OMA.S_mo_382704.main :=
  OMA.P_mo_382704.solution
