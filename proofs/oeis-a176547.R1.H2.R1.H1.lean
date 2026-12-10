import OMAReductions.R_oeis_a176547_R1_H2_R1

-- Step oeis-a176547.R1.H2.R1.H1: composite exponents of Mersenne primes.
-- Credit: @dreadloop

theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H1 := by
  intro p _ hp hMersenne
  exact hp (Nat.Prime.of_mersenne hMersenne)
