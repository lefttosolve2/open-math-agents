import OMAReductions.R_oeis_a284760_R2_H2_R1

-- Credit: @wqty123

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1.H2 := by
  intro n hn
  exact OMA.QuarticIff284760.original_iff hn
