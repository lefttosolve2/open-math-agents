import OMAReductions.R_oeis_a056636_R1

/-! Step `oeis-a056636.R1.H1`: every listed value of A056636 is even.  A finite check over the
46 entries of the literal list `terms`. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a056636_R1.H1 := by
  unfold OMA.R_oeis_a056636_R1.H1
  decide