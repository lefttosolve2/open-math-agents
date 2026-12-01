import OMAStatements.S_mo_424040

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hlo, hhi⟩ := hn
  interval_cases n <;> rfl
