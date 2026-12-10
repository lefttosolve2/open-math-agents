import OMAReductions.R_oeis_a236468_R1

theorem OMA.solution : OMA.R_oeis_a236468_R1.H1 := by
  intro n h1 h2
  exact absurd h2 (by omega)
