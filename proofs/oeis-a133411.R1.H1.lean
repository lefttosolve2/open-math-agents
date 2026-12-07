import OMAReductions.R_oeis_a133411_R1

open OMA.S_oeis_a133411

/-- Both sequences start with the junk/base value `1` at index `1`. -/
theorem OMA.solution : OMA.R_oeis_a133411_R1.H1 := by
  unfold OMA.R_oeis_a133411_R1.H1
  rfl