import OMAReductions.R_oeis_a129912_R1_H1_R1

-- Step oeis-a129912.R1.H1.R1.H2
/-! This is the lemma `finite_sieve_iff` proved in the parent reduction `oeis-a129912.R1`. -/

theorem OMA.solution : OMA.R_oeis_a129912_R1_H1_R1.H2 := by
  intro p hp
  exact OMA.R_oeis_a129912_R1.finite_sieve_iff p hp
