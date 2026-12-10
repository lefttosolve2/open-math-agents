import OMAReductions.R_oeis_a208675_R1

/-! Step `oeis-a208675.R1.H2`: `a 3 = 37`.  The counting recursion has depth `8` and branching `3`,
so the value is a finite computation. -/

theorem OMA.solution : OMA.R_oeis_a208675_R1.H2 := by
  unfold OMA.R_oeis_a208675_R1.H2 OMA.S_oeis_a208675.a
  decide