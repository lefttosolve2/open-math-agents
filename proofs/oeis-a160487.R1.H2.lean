import OMAReductions.R_oeis_a160487_R1

/-! Step `oeis-a160487.R1.H2`: `a 6 = -7497`.  The sequence is given by an explicit table
	erms, so the value is a list lookup. -/

theorem OMA.solution : OMA.R_oeis_a160487_R1.H2 := by
  unfold OMA.R_oeis_a160487_R1.H2 OMA.S_oeis_a160487.a
  decide