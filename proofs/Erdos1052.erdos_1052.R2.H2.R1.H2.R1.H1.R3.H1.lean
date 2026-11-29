import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

-- Credit: @sn31122
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e a S hq hq2 _ha hS heq M
  let f : ℕ → ℕ := fun t => (1 + t).factorization 2
  have hpow_eq : ∀ t ∈ M, 2 ^ f t = 1 + t := by
    intro t ht
    have hord := (Finset.mem_filter.mp ht).2
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [hord, mul_one] at h
    exact h
  have hf_ge2 : ∀ t ∈ M, 2 ≤ f t := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_filter.mp ht).1
    have htp : t.Prime := (hS t htS).1
    have ht2 : t ≠ 2 := (hS t htS).2.1
    have ht_ge3 : 3 ≤ t := by
      have := htp.two_le
      omega
    have hpow : 2 ^ f t = 1 + t := hpow_eq t ht
    by_contra hlt
    have hcases : f t = 0 ∨ f t = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at hpow
      omega
    · simp [h1] at hpow
      omega
  have hf_inj : Set.InjOn f (M : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have h1 : 2 ^ f t₁ = 1 + t₁ := hpow_eq t₁ (Finset.mem_coe.mp ht₁)
    have h2 : 2 ^ f t₂ = 1 + t₂ := hpow_eq t₂ (Finset.mem_coe.mp ht₂)
    rw [hfeq] at h1
    omega
  have hMS : M ⊆ S := Finset.filter_subset _ S
  have h2_eq : 2 ^ ∑ t ∈ M, f t = ∏ t ∈ M, (1 + t) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun t ht => hpow_eq t ht)
  have hM_dvd_S : (∏ t ∈ M, (1 + t)) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_sdiff hMS]
    exact dvd_mul_left _ _
  have h_dvd : 2 ^ ∑ t ∈ M, f t ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
    have h1 : 2 ^ ∑ t ∈ M, f t ∣ (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) := by
      rw [h2_eq]
      exact dvd_mul_of_dvd_right hM_dvd_S ((1 + 2 ^ a) * (1 + q ^ e))
    rw [heq, mul_assoc] at h1
    exact h1
  have hq_mod : q % 2 = 1 := by
    by_contra h
    have h2dvd : 2 ∣ q := ⟨q / 2, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · exact hq2 h2.symm
  have hqe_mod : (q ^ e) % 2 = 1 := by
    rw [Nat.pow_mod, hq_mod]
    simp
  have hprod_odd : ∀ s : Finset ℕ, (∀ p ∈ s, p % 2 = 1) → (∏ p ∈ s, p) % 2 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert x s hxs ih =>
      intro hs
      rw [Finset.prod_insert hxs, Nat.mul_mod]
      have hx1 : x % 2 = 1 := hs x (Finset.mem_insert_self x s)
      have hs1 : (∏ p ∈ s, p) % 2 = 1 := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      simp [hx1, hs1]
  have hS_mod : (∏ p ∈ S, p) % 2 = 1 := by
    apply hprod_odd
    intro p hp
    by_contra h
    have h2dvd : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases (hS p hp).1.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · exact (hS p hp).2.1 h2.symm
  have hodd_mod : (q ^ e * ∏ p ∈ S, p) % 2 = 1 := by
    rw [Nat.mul_mod, hqe_mod, hS_mod]
  have hpow_le : ∑ t ∈ M, f t ≤ a + 1 := by
    by_contra hlt
    have h1 : a + 1 + 1 ≤ ∑ t ∈ M, f t := by omega
    have h2 : 2 ^ (a + 1 + 1) ∣ 2 ^ ∑ t ∈ M, f t :=
      ⟨2 ^ (∑ t ∈ M, f t - (a + 1 + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
    have h3 : 2 ^ (a + 1) * 2 ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) :=
      dvd_trans h2 h_dvd
    rcases h3 with ⟨c, hc⟩
    have h4 : q ^ e * ∏ p ∈ S, p = 2 * c :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) (by rw [hc, mul_assoc])
    omega
  have hcard_sum : ∀ A : Finset ℕ, (∀ x ∈ A, 2 ≤ x) → A.card * (A.card + 3) ≤ 2 * ∑ x ∈ A, x := by
    intro A hA
    induction hn : A.card generalizing A with
    | zero => simp
    | succ n ih =>
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      let m := A.max' hne
      have hm_mem : m ∈ A := Finset.max'_mem A hne
      have hm_ge : 2 ≤ m := hA m hm_mem
      have hB_card : (A.erase m).card = n := by
        have h := Finset.card_erase_of_mem hm_mem
        omega
      have hB_ge : ∀ x ∈ A.erase m, 2 ≤ x := fun x hx => hA x (Finset.mem_erase.mp hx).2
      have hIH : n * (n + 3) ≤ 2 * ∑ x ∈ A.erase m, x := ih (A.erase m) hB_ge hB_card
      have hsum : ∑ x ∈ A, x = m + ∑ x ∈ A.erase m, x := by
        conv_lhs => rw [← Finset.insert_erase hm_mem]
        rw [Finset.sum_insert (by simp)]
      have hinj : Set.InjOn (fun x => x - 2) (A : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx2 : 2 ≤ x := hA x (Finset.mem_coe.mp hx)
        have hy2 : 2 ≤ y := hA y (Finset.mem_coe.mp hy)
        omega
      have hsub : A.image (fun x => x - 2) ⊆ Finset.range (m - 1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hx2 : 2 ≤ x := hA x hx
        have hxm : x ≤ m := Finset.le_max' A x hx
        exact Finset.mem_range.mpr (by omega)
      have hcard_le : A.card ≤ m - 1 := by
        calc A.card = (A.image (fun x => x - 2)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (m - 1)).card := Finset.card_le_card hsub
          _ = m - 1 := Finset.card_range (m - 1)
      have hmul : (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * n + 4 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hsum, hmul]
      omega
  have hA_ge : ∀ x ∈ M.image f, 2 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    exact hf_ge2 t ht
  have hA_card : (M.image f).card = M.card := Finset.card_image_of_injOn hf_inj
  have hA_sum : ∑ x ∈ M.image f, x = ∑ t ∈ M, f t := by
    rw [Finset.sum_image]
    intro t₁ ht₁ t₂ ht₂ hfeq
    exact hf_inj ht₁ ht₂ hfeq
  have hbound := hcard_sum (M.image f) hA_ge
  rw [hA_card, hA_sum] at hbound
  omega
