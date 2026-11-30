import OMAStatements.S_mo_439675

theorem OMA.solution : type_of% @OMA.S_mo_439675.main := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_439675.CoprimeFree
    decide +kernel
  · unfold OMA.S_mo_439675.CoprimeFree
    decide +kernel
  · intro p _ h15
    interval_cases p <;> decide +kernel
