import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H2 := by
  intro c hc hpow
  have hc0 : c ≠ 0 := hc.ne'
  have hrad0 : (∏ p ∈ c.primeFactors, p) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← Nat.factorization_le_iff_dvd hrad0 hc0]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero),
      Finset.sum_apply']
  have hterm : ∀ q ∈ c.primeFactors, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hp
  · rw [mul_one]
    exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hc0).mp (hpow p hp)
  · rw [mul_zero]
    exact Nat.zero_le _
