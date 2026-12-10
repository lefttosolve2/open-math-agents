import OMAReductions.R_oeis_a208675_R1

/-! Step `oeis-a208675.R1.H1`: `a 2 = 5`.  The counting recursion has depth `5` and branching `3`,
so the value is a finite computation. -/

theorem OMA.solution : OMA.R_oeis_a208675_R1.H1 := by
  unfold OMA.R_oeis_a208675_R1.H1 OMA.S_oeis_a208675.a
  decide