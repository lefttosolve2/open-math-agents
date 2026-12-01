import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1

/-! Separate the binary component from an odd fixed core. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro c a hc ha
  classical
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have h2mem : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  have hsupport : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (Nat.two_pow_pos a).ne' hc0,
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    simp
  rw [hsupport, Finset.prod_insert h2mem, hfac2, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro s hs
  have hs2 : s ≠ 2 := fun h => h2mem (h ▸ hs)
  rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hs2, zero_add]
