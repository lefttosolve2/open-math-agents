import OMAStatements.S_mo_400612

open OMA.S_mo_400612


theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hN hm hdiv
  by_contra h
  push Not at h
  interval_cases n <;> interval_cases m <;> norm_num at hdiv
