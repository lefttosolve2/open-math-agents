import OMAStatements.S_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main := by
  intro m hm n hn
  simp only [Finset.mem_Icc] at hm
  obtain ⟨hm2, hm4⟩ := hm
  simp only [Finset.mem_range] at hn
  interval_cases m <;> interval_cases n <;> decide +kernel
