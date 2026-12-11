import OMAStatements.S_mo_98330

theorem OMA.solution : type_of% @OMA.S_mo_98330.main := by
  refine ⟨{2, 4, 11, 15}, {6, 8, 13, 17}, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro k hk₁ hk₄
    interval_cases k <;> decide
  · decide
