import OMAReductions.R_oeis_a182049_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a182049_R1_H2_R1.H1 := by
  intro m h1 h2
  interval_cases m <;> decide +kernel
