import OMAReductions.R_oeis_a351494_R1

theorem OMA.solution : OMA.R_oeis_a351494_R1.H1 := by
  intro n _ h x hx
  apply h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(n : ℚ) * x + 1, ?_⟩
  push_cast
  linear_combination -(n : ℚ) * hx
