import OMAStatements.S_mo_293764

theorem OMA.solution : type_of% @OMA.S_mo_293764.main := by
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hlo := hn'.1
  have hhi := hn'.2
  interval_cases n <;> decide
