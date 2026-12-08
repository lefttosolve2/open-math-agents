import OMAReductions.R_oeis_a160487_R1

/-!
Step oeis-a160487.R1.H3. `a 7` is entry `7 - 2 = 5` of the listed terms, which is `210`;
checked by evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a160487_R1.H3 := by
  unfold OMA.R_oeis_a160487_R1.H3
  decide
