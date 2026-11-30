import OMAReductions.R_oeis_a120123_R1

theorem OMA.solution : OMA.R_oeis_a120123_R1.H1 := by
  simp only [OMA.R_oeis_a120123_R1.H1, Set.mem_ofPred_eq,
    OMA.S_oeis_a120123.IsDigitProductTotientSumFixedPoint]
  decide
