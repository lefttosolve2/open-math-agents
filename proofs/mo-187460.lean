import OMAStatements.S_mo_187460

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := fun L C hL => ⟨by ring, fun h => by simp at h; nlinarith⟩
