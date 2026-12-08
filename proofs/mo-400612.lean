import OMAStatements.S_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn2 hn25 hm hdvd
  by_contra hlt
  have hmn : m ≤ n := by omega
  interval_cases n <;> interval_cases m <;> norm_num at hdvd
