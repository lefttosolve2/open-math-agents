import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3.H2
-- Credit: @trnorga

lemma OMA.two_pow_dvd {O : Finset ℕ} {n : ℕ} (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨k, hk⟩ := ((hO p hp).1.odd_of_ne_two (hO p hp).2).pow (n := n.factorization p)
  exact ⟨k + 1, by omega⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H2 := by
  intro n hpos hb
  have hO : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩
  have hd := (OMA.two_pow_dvd (n := n) hO).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) (Finset.erase_subset 2 _))
  rw [hb] at hd
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hco : Nat.Coprime (2 ^ (n.primeFactors.erase 2).card) (ordCompl[2] n) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hpos.ne')
  have h2n : 2 * n = 2 ^ (n.factorization 2 + 1) * ordCompl[2] n := by
    conv_lhs => rw [← hsplit]
    ring
  rw [h2n] at hd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hco.dvd_of_dvd_mul_right hd)
