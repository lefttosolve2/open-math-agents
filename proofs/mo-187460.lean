import OMAStatements.S_mo_187460

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, fun h => ?_⟩
  simp at h
  nlinarith
