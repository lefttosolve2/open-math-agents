import OMAReductions.R_oeis_a329931_R2

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a329931_R2.H2 := by
  intro n hn hlt
  interval_cases n <;> decide
