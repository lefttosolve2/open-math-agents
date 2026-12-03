import OMAStatements.S_mo_382704

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨by simp, by simp, ?_, Module.finrank_self ℂ⟩
  ext x
  simp
