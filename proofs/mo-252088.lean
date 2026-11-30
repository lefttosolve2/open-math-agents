import OMAStatements.S_mo_252088

-- The same finite check covers the binary and ternary alphabets.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_252088.main := by
  constructor <;> intro n lower upper <;> interval_cases n <;> decide +kernel
