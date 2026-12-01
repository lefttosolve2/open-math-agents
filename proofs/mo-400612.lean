import OMAStatements.S_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hn' hm hd
  by_contra! hmn
  have hm' : m ≤ 25 := hmn.trans hn'
  interval_cases n <;> interval_cases m <;> norm_num at hd
