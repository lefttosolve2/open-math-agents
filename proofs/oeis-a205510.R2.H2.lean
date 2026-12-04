import OMAReductions.R_oeis_a205510_R2

-- Credit: @wqty123

theorem OMA.solution : OMA.R_oeis_a205510_R2.H2 := by
  intro m hp hq
  exact OMA.R_oeis_a205510_R2.hamming_four m
