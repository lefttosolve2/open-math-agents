import OMAReductions.R_oeis_a284760_R2_H2_R1

-- Step oeis-a284760.R2.H2.R1.H2
/-! This is the theorem `OMA.QuarticIff284760.original_iff` proved in the parent reduction `oeis-a284760.R2`. -/

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1.H2 := by
  intro n hn
  exact OMA.QuarticIff284760.original_iff hn
