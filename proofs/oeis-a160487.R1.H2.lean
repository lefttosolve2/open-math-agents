import OMAReductions.R_oeis_a160487_R1

/-!
Step oeis-a160487.R1.H2. `a 6` is entry `6 - 2 = 4` of the listed terms, which is `-7497`;
checked by evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a160487_R1.H2 := by
  unfold OMA.R_oeis_a160487_R1.H2
  decide
