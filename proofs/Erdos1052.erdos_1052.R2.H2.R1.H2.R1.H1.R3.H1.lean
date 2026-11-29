import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3
-- Credit: @AdrianNO1
-- H1 := ∀ q e a : ℕ, ∀ S : Finset ℕ,     q.Prime → q ≠ 2 → 1 ≤ a →     (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →     (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =       2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →     let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)     M.card * (M.card + 3) ≤ 2 * (a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e a S hq hq2 ha hS heq M
  have key : ∀ K : Finset ℕ, (∀ x ∈ K, 2 ≤ x) → K.card * (K.card + 3) ≤ 2 * ∑ x ∈ K, x := by
    intro K
    induction K using Finset.induction_on_max with
    | empty => intro _; simp
    | insert x s hlt ih =>
      intro h2
      have hxs : x ∉ s := fun hx => lt_irrefl x (hlt x hx)
      have hs2 : ∀ y ∈ s, 2 ≤ y := fun y hy => h2 y (Finset.mem_insert_of_mem hy)
      have hx2 : 2 ≤ x := h2 x (Finset.mem_insert_self x s)
      have hsub : s ⊆ Finset.Ico 2 x := fun y hy =>
        Finset.mem_Ico.2 ⟨hs2 y hy, hlt y hy⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have hc2 : s.card + 2 ≤ x := by omega
      have ih' := ih hs2
      rw [Finset.card_insert_of_notMem hxs, Finset.sum_insert hxs]
      nlinarith
  have hP0 : ∀ p ∈ S, ¬ 2 ∣ p := fun p hp h =>
    (hS p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 h).symm
  have hoddP : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    exact hP0 p hp h2
  have hq0 : ¬ 2 ∣ q ^ e := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have hprod0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hX0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hR : (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have hodd : ¬ 2 ∣ q ^ e * ∏ p ∈ S, p := by
      intro h
      rcases Nat.prime_two.dvd_mul.1 h with h | h
      · exact hq0 h
      · exact hoddP h
    rw [mul_assoc, Nat.factorization_mul (by positivity)
      (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hprod0), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  have hL : ((1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)).factorization 2
      = ((1 + 2 ^ a) * (1 + q ^ e)).factorization 2 + ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hX0, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
  rw [heq, hR] at hL
  have hsumS : ∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1 := by omega
  have hMS : M ⊆ S := Finset.filter_subset _ _
  have hsumM : ∑ t ∈ M, (1 + t).factorization 2 ≤ a + 1 :=
    le_trans (Finset.sum_le_sum_of_subset hMS) hsumS
  have hpow : ∀ t ∈ M, 2 ^ (1 + t).factorization 2 = 1 + t := by
    intro t ht
    have h1 := (Finset.mem_filter.1 ht).2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at h2
    exact h2
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hpow x hx
    have h2 := hpow y hy
    simp only at hxy
    rw [hxy] at h1
    omega
  have hge : ∀ k ∈ M.image (fun t => (1 + t).factorization 2), 2 ≤ k := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
    have h1 := hpow t ht
    have ht3 : 3 ≤ t := by
      have := (hS t (hMS ht)).1.two_le
      have := hP0 t (hMS ht)
      omega
    by_contra hlt
    interval_cases h : (1 + t).factorization 2 <;> omega
  have := key _ hge
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at this
  omega

