import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have hm0 : m ≠ 0 := hm.ne'
  have hB : Erdos367.B 2 m =
      ∏ p ∈ m.primeFactors, if 2 ≤ m.factorization p then p ^ m.factorization p else 1 := by
    unfold Erdos367.B
    rw [Nat.support_factorization, ← Finset.prod_filter]
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.factorization_prod_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  rw [hB, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_rhs => rw [hm_eq, ← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ m.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime hm0 (Nat.dvd_of_mem_primeFactors hp)
  rw [← pow_mul]
  split_ifs with he2
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hp_prime.pos (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right hp_prime.pos (by omega)
