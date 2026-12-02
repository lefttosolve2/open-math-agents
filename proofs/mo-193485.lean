import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨?_, ?_⟩
  · intro c r hr ⟨h0, h1⟩
    linarith [abs_lt.mp h0, abs_lt.mp h1]
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
