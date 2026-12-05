import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have e : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    (Nat.prod_factorization_pow_eq_self hm.ne').symm
  have hB : Erdos367.B 2 m
      = ∏ p ∈ m.primeFactors, if 2 ≤ m.factorization p then p ^ m.factorization p else 1 := by
    unfold Erdos367.B
    rw [Finset.prod_filter, Nat.support_factorization]
  conv_rhs => rw [e]
  rw [hB, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ m.factorization p :=
    hpp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [← pow_mul]
  split_ifs with h
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hpp.pos (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right hpp.pos (by omega)
