import OMAReductions.R_oeis_a227759_R1_H2_R1

-- Step oeis-a227759.R1.H2.R1.H2
/-! This is the lemma `f_eq_zero` proved in the parent reduction `oeis-a227759.R1`. -/

theorem OMA.solution : OMA.R_oeis_a227759_R1_H2_R1.H2 := by
  intro n
  exact OMA.R_oeis_a227759_R1.f_eq_zero n
