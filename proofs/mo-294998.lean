import OMAStatements.S_mo_294998

-- Problem: mo-294998
-- Credit: @zimmmo
-- A finite check for n = 1, ..., 40.

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_294998.main := by
  intro n h1 h40
  interval_cases n <;> decide +kernel
