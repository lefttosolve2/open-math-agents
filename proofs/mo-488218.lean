import OMAStatements.S_mo_488218

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk A)
  exact ⟨B, hB.1, hB.2⟩
