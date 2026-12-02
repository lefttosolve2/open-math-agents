import OMAStatements.S_mo_75039

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  constructor
  · intro i k hi1 hi2 hk1 hk2 hmod
    interval_cases i <;> interval_cases k <;> omega
  · exact ⟨4, 5, by norm_num⟩
