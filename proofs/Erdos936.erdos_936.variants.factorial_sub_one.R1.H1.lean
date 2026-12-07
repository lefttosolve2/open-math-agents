import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1

-- Adapted from the factorial-plus-one proof by @NoahPuckett-IO.
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H1 := by
  intro c _ h
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  intro p hp q hq ne
  exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) ne)
