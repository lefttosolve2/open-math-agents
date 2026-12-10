import OMAReductions.R_oeis_a045999_R1

/-! Step `oeis-a045999.R1.H1`: `(word 0).length = 1`, the base value of the word sequence:
`word 0` is the singleton list `[true]`. -/

theorem OMA.solution : OMA.R_oeis_a045999_R1.H1 := by
  unfold OMA.R_oeis_a045999_R1.H1 OMA.S_oeis_a045999.word
  rfl