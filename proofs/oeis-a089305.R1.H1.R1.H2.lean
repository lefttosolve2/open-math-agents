import OMAReductions.R_oeis_a089305_R1_H1_R1

-- Step oeis-a089305.R1.H1.R1.H2
/-! This is the lemma `prime_iff_wilson_sieve` proved in the parent reduction `oeis-a089305.R1`. -/

theorem OMA.solution : OMA.R_oeis_a089305_R1_H1_R1.H2 := by
  intro n m hn hm
  exact OMA.R_oeis_a089305_R1.prime_iff_wilson_sieve hn hm
