import OMAReductions.R_oeis_a160487_R1

/-! Step `oeis-a160487.R1.H3`: `a 7 = 210`.  The sequence is given by an explicit table
	erms, so the value is a list lookup. -/

theorem OMA.solution : OMA.R_oeis_a160487_R1.H3 := by
  unfold OMA.R_oeis_a160487_R1.H3 OMA.S_oeis_a160487.a
  decide