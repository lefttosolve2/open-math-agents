import OMAReductions.R_oeis_a278834_R1

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  interval_cases n <;> decide
