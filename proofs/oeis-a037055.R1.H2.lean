import OMAReductions.R_oeis_a037055_R1

theorem OMA.solution : OMA.R_oeis_a037055_R1.H2 := by
  intro s a b ha hb
  exact le_antisymm (ha.2 hb.1) (hb.2 ha.1)
