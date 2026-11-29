import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H1
-- Credit: @trnorga

lemma OMA.sum_ge (K : Finset ℕ) (hK : ∀ k ∈ K, 2 ≤ k) : K.card * (K.card + 3) ≤ 2 * ∑ k ∈ K, k := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert m K hlt ih =>
    have hm : m ∉ K := fun h => lt_irrefl _ (hlt m h)
    rw [Finset.card_insert_of_notMem hm, Finset.sum_insert hm]
    have ih' := ih (fun k hk => hK k (Finset.mem_insert_of_mem hk))
    have hsub : K ⊆ Finset.Ico 2 m := fun k hk =>
      Finset.mem_Ico.2 ⟨hK k (Finset.mem_insert_of_mem hk), hlt k hk⟩
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hc
    have := hK m (Finset.mem_insert_self _ _)
    have hc' : K.card + 2 ≤ m := by omega
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H1 := by
  intro c hc a S b u ha hS3 hS h M
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb2 : 2 ∣ b := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  set k : ℕ → ℕ := fun t => (1 + t).factorization 2
  have hMk : ∀ t ∈ M, 1 + t = 2 ^ k t := fun t ht => by
    have h1 := (Finset.mem_filter.1 ht).2
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at this; exact this.symm
  have hM3 : ∀ t ∈ M, 3 ≤ t := fun t ht =>
    (Finset.mem_Icc.1 (hS3 (Finset.mem_filter.1 ht).1)).1
  have hinj : Set.InjOn k M := fun t ht t' ht' he => by
    have h1 := hMk t ht; have h2 := hMk t' ht'
    rw [show k t = k t' from he] at h1; omega
  have hk2 : ∀ x ∈ M.image k, 2 ≤ x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    have h1 := hMk t ht; have h3 := hM3 t ht
    by_contra hlt
    interval_cases hk : k t <;> (norm_num at h1; try omega)
  have hsum : ∑ t ∈ M, k t ≤ a + 1 := by
    have hd : 2 ^ (∑ t ∈ M, k t) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      have h1 : ∏ t ∈ M, 2 ^ k t ∣ ∏ p ∈ S, (1 + p) := by
        rw [← Finset.prod_congr rfl hMk]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      refine h1.trans (Dvd.intro_left u ?_)
      rw [h]; simp only [b]; ring
    have hodd : Nat.Coprime (2 ^ (∑ t ∈ M, k t)) (c * ∏ p ∈ S, p) := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ?_ ?_)
      · exact (Nat.coprime_two_left).2 hc
      · refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes Nat.prime_two (hS p hp).1).2
          (fun e => (hS p hp).2 (e ▸ hb2))
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hodd.dvd_of_dvd_mul_right hd)
  have := OMA.sum_ge _ hk2
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at this
  omega
