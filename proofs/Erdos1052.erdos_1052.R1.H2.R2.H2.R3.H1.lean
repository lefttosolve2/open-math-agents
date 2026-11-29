import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H1 := by
  intro n hn h5n
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hnpos.ne'
  have h5p : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5p, h5n, hnpos.ne'⟩
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    by_cases hne : (n.primeFactors.erase 5).Nonempty
    · obtain ⟨q, hq⟩ := hne
      obtain ⟨hq5, hqmem⟩ := Finset.mem_erase.mp hq
      have hq2 : q ≠ 2 := fun h => h2not (h ▸ hqmem)
      have hqp := Nat.prime_of_mem_primeFactors hqmem
      have hsub : ({5, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h5mem
        · exact hqmem
      have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
      rw [Finset.prod_pair hq5.symm, hsum] at hdvd
      have h2_5 : 2 ∣ 1 + 5 ^ n.factorization 5 := by
        obtain ⟨k, hk⟩ := (h5p.odd_of_ne_two (by decide)).pow (n := n.factorization 5)
        exact ⟨k + 1, by omega⟩
      have h2_q : 2 ∣ 1 + q ^ n.factorization q := by
        obtain ⟨k, hk⟩ := (hqp.odd_of_ne_two hq2).pow (n := n.factorization q)
        exact ⟨k + 1, by omega⟩
      have h4 : 4 ∣ 2 * n := (show 4 = 2 * 2 by decide) ▸ (mul_dvd_mul h2_5 h2_q).trans hdvd
      have h2n : 2 ∣ n := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
      exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hnpos.ne'⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsing : n.primeFactors = {5} := by
        ext p
        simp only [Finset.mem_singleton]
        constructor
        · intro hp
          by_contra hp5
          have : p ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨hp5, hp⟩
          rw [hne] at this
          exact Finset.notMem_empty p this
        · rintro rfl
          exact h5mem
      rw [hsing, Finset.prod_singleton] at hsum hself
      have : n = 1 := by omega
      subst this
      omega
  have h5er : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, h5mem⟩
  have hrat_full : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hcongr :
        ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) =
          ∏ p ∈ n.primeFactors,
            (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      push_cast
      field_simp
      ring
    rw [hcongr, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hsum, hself]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    push_cast
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h5er] at hrat_full
  rw [Nat.factorization_def n Nat.prime_two, ← mul_assoc] at hrat_full
  exact hrat_full
