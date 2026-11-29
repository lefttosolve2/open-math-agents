import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
    exact (odd_one.add_odd
      (((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow)).two_dvd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2 * n ≠ 0)).mp hdvd
  rwa [Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at hle
