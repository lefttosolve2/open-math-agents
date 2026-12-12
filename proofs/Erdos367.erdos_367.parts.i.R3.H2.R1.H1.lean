import OMAReductions.R_Erdos367_erdos_367_parts_i_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H1 := by
  intro m hm
  unfold Erdos367.B
  rw [Nat.support_factorization]
  constructor
  · exact Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  rw [Finset.prod_filter, Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
      apply Finset.prod_le_prod'
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have ha := h.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
      split
      · rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right h.pos (by omega)
      · rw [one_mul, show m.factorization p = 1 by omega, pow_one]
    _ = m ^ 2 := by
      rw [Finset.prod_pow]
      exact congrArg (fun x : ℕ => x ^ 2) (Nat.prod_primeFactors_pow_factorization hm.ne').symm

