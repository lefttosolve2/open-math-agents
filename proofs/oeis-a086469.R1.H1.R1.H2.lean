import OMAReductions.R_oeis_a086469_R1_H1_R1

theorem OMA.solution :
    OMA.R_oeis_a086469_R1_H1_R1.H2 := by
  intro n hn hs hBoth
  exact Murthy.single_three hn hs hBoth
