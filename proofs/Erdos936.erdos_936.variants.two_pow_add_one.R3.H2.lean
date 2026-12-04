import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

-- Reused by lts-wiki: OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H2 states the same proposition as OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H1,
-- solved in proofs/Erdos936.erdos_936.variants.factorial_add_one.R1.H1.lean (LTS f29c9f5). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos936.erdos_936.variants.factorial_add_one.R1.H1.lean (via LTS Wiki)

-- Step Erdos936.erdos_936.variants.factorial_add_one.R1.H1: hypothesis H1 of reduction Erdos936.erdos_936.variants.factorial_add_one.R1
-- Credit: @NoahPuckett-IO
-- Write c as the product of p ^ v_p(c) over its prime factors; powerful means every v_p(c) is at least 2.

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H2 := by
  intro c hc hpow
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc.ne']
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact Nat.pow_dvd_pow p ((hprime.pow_dvd_iff_le_factorization hc.ne').mp (hpow p hp))
