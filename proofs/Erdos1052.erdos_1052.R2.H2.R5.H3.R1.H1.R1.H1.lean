import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1.H1 := by
  intro a c ha even_a odd_c p prime mersenne divides
  have hc : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := odd_c; omega
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero 2)
  have hpow : (2 : ℕ) ^ a ≠ 0 := by positivity
  obtain ⟨q, hq, hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp divides
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.mem_insert] at hq
  rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply] at hd
  rcases hq with rfl | hq
  · rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc,
      add_zero] at hd
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [mersenne, mul_one] at eqn
    have two_le : 2 ≤ (1 + p).factorization 2 := by
      have hp := prime.two_le
      by_contra! hsmall
      interval_cases (1 + p).factorization 2 <;> norm_num at eqn <;> omega
    have four : 4 ∣ 1 + p := by
      rw [← eqn]
      exact pow_dvd_pow 2 two_le
    letI : Fact p.Prime := ⟨prime⟩
    obtain ⟨j, rfl⟩ := even_a
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at zero
    rw [pow_add] at zero
    have square : ((2 : ZMod p) ^ j) ^ 2 = -1 := by
      rw [pow_two]
      exact eq_neg_of_add_eq_zero_right zero
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one square (by omega)).elim
  · have hq2 : 2 ≠ q := fun eqn => hc (eqn ▸ Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg hq2, zero_add] at hd
    exact hd.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ c.factorization t) hq)
