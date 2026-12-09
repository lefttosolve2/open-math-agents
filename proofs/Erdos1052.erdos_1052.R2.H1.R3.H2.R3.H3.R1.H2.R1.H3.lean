import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H3.lean of this repository (Apache 2.0), adapted to this identical step.

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @DPS0340
-- For each odd prime p of n, 1 + p^e is even, so 2^(number of odd primes) divides the product,
-- which is 2n; hence that number is at most the 2-adic valuation of 2n, i.e. v_2(n) + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1.H3 := by
  intro n hn hprod
  have h := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) _ fun p hp =>
    even_iff_two_dvd.1 (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (Finset.ne_of_mem_erase hp)).pow)).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p)
      (Finset.erase_subset 2 n.primeFactors))
  rw [hprod, Finset.prod_const, Nat.prime_two.pow_dvd_iff_le_factorization (by omega),
    Nat.factorization_mul (by norm_num) hn.ne'] at h
  simpa [Nat.Prime.factorization_self Nat.prime_two, add_comm] using h
