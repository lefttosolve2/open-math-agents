import OMAReductions.R_oeis_a162657_R1_H1_R1

theorem OMA.solution :
    OMA.R_oeis_a162657_R1_H1_R1.H2 := by
  intro m
  exact OMA.R_oeis_a162657_R1.sigma_eq m
