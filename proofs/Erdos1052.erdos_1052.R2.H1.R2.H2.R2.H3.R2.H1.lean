import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H3.R2.H1
-- Credit: @heftystepon123-bit

open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2.H1 := by
  intro n hn S R hS4
  have hpos := hn.2
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
    exact (odd_one.add_odd
      (((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow)).two_dvd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hdvd
  rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at hle
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp; simp only [S, Finset.mem_filter, Finset.mem_erase] at hp ⊢; exact ⟨hp.2.1, hp.1⟩
  have ha3 : 3 ≤ n.factorization 2 := by have := Finset.card_le_card hsub; omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mpr (by omega), hpos.ne'⟩
  have hRS_disj : Disjoint R S := Finset.disjoint_filter.mpr fun p _ h1 h2 => h1.2 h2.2
  have hRS_un : R ∪ S = n.primeFactors.erase 2 := by
    ext p; simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]; tauto
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have hqeq : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      push_cast; field_simp; ring
    have hprodQ : ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
      norm_cast
      rw [hprod, hself]; push_cast
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      field_simp
    rw [← Finset.mul_prod_erase _ _ h2mem, ← hRS_un, Finset.prod_union hRS_disj] at hprodQ
    have hSp : ∏ p ∈ S, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hSp, ← mul_assoc] at hprodQ
    exact hprodQ
  have h16 : (16 / 9 : ℚ) ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
    have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
      have : (2 : ℕ) ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by omega) ha3
      exact_mod_cast this
    have hinv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h8
    have hX0 : 0 ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    nlinarith [hqeq, hinv, hX0]
  exact ⟨ha3, hqeq, h16⟩
