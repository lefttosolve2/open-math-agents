import OMAReductions.R_oeis_a343564_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hn h1
  interval_cases n <;> (unfold OMA.S_oeis_a343564.a; decide +kernel)
