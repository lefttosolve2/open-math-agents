import OMAReductions.R_oeis_a088643_R1_H1_R2

-- Step oeis-a088643.R1.H1.R2.H1
/-! This hypothesis is proved in its own reduction file `reductions/oeis-a088643.R1.H1.R2.lean` as `contracted_row`; the step cites that proof. -/

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2.H1 := by
  exact OMA.R_oeis_a088643_R1_H1_R2.contracted_row
