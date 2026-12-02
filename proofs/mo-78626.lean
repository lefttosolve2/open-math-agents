import OMAStatements.S_mo_78626

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  refine ⟨fun p hp hpr => ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · interval_cases p <;> first | decide | (exfalso; norm_num at hpr)
  · intro n hn
    simp only [Finset.mem_Ioo] at hn
    omega
