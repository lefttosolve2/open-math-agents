import OMAReductions.R_oeis_a278834_R1


theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a278834.v
  interval_cases n <;> norm_num [Nat.fib_add_two]
