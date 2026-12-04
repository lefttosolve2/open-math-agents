import OMAStatements.S_arxiv_2304_13823

open OMA.S_arxiv_2304_13823

private lemma loop_mul_eq_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (b : Fin k → ℚ)
    (hden : ∏ t, b t + (-1) ^ (k - 1) ≠ 0) :
    Aloop k b * Mloop k b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hne : i ≠ i + 1 := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_add, Fin.val_one'] at hval
    have hi := i.isLt
    have h1 : (1 : ℕ) % k = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hval
    by_cases hlast : (i : ℕ) + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : (i : ℕ) + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hsum : ∑ r : Fin k, Aloop k b i r * Mloop k b r j =
      b i * Mloop k b i j + Mloop k b (i + 1) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (i + 1)⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase (i + 1), Aloop k b i r * Mloop k b r j = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_erase] at hr
      simp [Aloop, hr.1, hr.2.1]
    rw [hrest, add_zero]
    simp [Aloop, hne.symm]
  rw [hsum]
  unfold Mloop
  set D : ℚ := ∏ t, b t + (-1) ^ (k - 1)
  have hterm_eq : ∀ (x : Fin k), (Fin.ofNat k ((x : ℕ))) = x := fun x => by
    apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
  have hneg1 : ((-1 : Fin k) : ℕ) = k - 1 := by
    have hk1 : k ≠ 1 := by omega
    have h1m : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_neg]
    simp [hk1, h1m]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hji0 : ((i - i : Fin k) : ℕ) = 0 := by simp
    have hm1 : ((i - 1 - i : Fin k) : ℕ) = k - 1 := by
      have : (i - 1 - i : Fin k) = (-1 : Fin k) := by abel
      rw [this, hneg1]
    have hji1 : ((i - (i + 1) : Fin k) : ℕ) = k - 1 := by
      have : (i - (i + 1) : Fin k) = (-1 : Fin k) := by abel
      rw [this, hneg1]
    have hm2 : ((i + 1 - 1 - i : Fin k) : ℕ) = 0 := by
      have : (i + 1 - 1 - i : Fin k) = 0 := by abel
      rw [this, Fin.val_zero]
    rw [hji0, hm1, hji1, hm2, pow_zero, one_mul, Finset.prod_range_zero, mul_one]
    have hprod_all : b i * ∏ t ∈ Finset.range (k - 1), b (i + 1 + Fin.ofNat k t) = ∏ t : Fin k, b t := by
      have hbij : ∏ t ∈ Finset.range (k - 1), b (i + 1 + Fin.ofNat k t) =
          ∏ r ∈ Finset.univ.erase i, b r := by
        refine Finset.prod_bij (fun t _ => i + 1 + Fin.ofNat k t) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht
          rw [Finset.mem_range] at ht
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hsub : (1 + Fin.ofNat k t : Fin k) = 0 := by
            have := congrArg (fun z => z - i) heq
            simpa [add_assoc] using this
          have hval := congrArg Fin.val hsub
          simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat, Fin.val_zero] at hval
          have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : t % k = t := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_range] at ht₁ ht₂
          have h1 : Fin.ofNat k t₁ = Fin.ofNat k t₂ := add_left_cancel heq
          have h2 := congrArg Fin.val h1
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : t₁ < k),
            Nat.mod_eq_of_lt (by omega : t₂ < k)] at h2
          exact h2
        · intro r hr
          rw [Finset.mem_erase] at hr
          let d : Fin k := r - (i + 1)
          have hd_lt : (d : ℕ) < k - 1 := by
            have hne_last : d ≠ (-1 : Fin k) := by
              intro h
              apply hr.1
              have : r - (i + 1) = -1 := h
              calc r = (r - (i + 1)) + (i + 1) := by abel
                _ = -1 + (i + 1) := by rw [this]
                _ = i := by abel
            have hd_ne : (d : ℕ) ≠ k - 1 := fun h => hne_last (Fin.ext (h.trans hneg1.symm))
            have := d.isLt
            omega
          refine ⟨(d : ℕ), Finset.mem_range.mpr hd_lt, ?_⟩
          rw [hterm_eq d]
          dsimp [d]
          abel
      rw [hbij, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hsum_num : b i * ((∏ t ∈ Finset.range (k - 1), b (i + 1 + Fin.ofNat k t)) / D) +
        (-1) ^ (k - 1) / D = (b i * ∏ t ∈ Finset.range (k - 1), b (i + 1 + Fin.ofNat k t) + (-1) ^ (k - 1)) / D := by
      ring
    rw [hsum_num, hprod_all]
    exact div_self hden
  · rw [if_neg hij]
    have hji_ne0 : (j - i : Fin k) ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    have hji_pos : 0 < ((j - i : Fin k) : ℕ) := Nat.pos_of_ne_zero (fun h => hji_ne0 (Fin.ext h))
    have hji_step : ((j - (i + 1) : Fin k) : ℕ) + 1 = ((j - i : Fin k) : ℕ) := by
      have heq : (j - (i + 1) : Fin k) = (j - i : Fin k) - 1 := by abel
      rw [heq, Fin.val_sub_one_of_ne_zero hji_ne0]
      omega
    have hm_step : ((i + 1 - 1 - j : Fin k) : ℕ) = ((i - 1 - j : Fin k) : ℕ) + 1 := by
      have heq1 : (i + 1 - 1 - j : Fin k) = i - j := by abel
      have heq2 : (i - 1 - j : Fin k) = (i - j) - 1 := by abel
      have hij_ne0 : (i - j : Fin k) ≠ 0 := sub_ne_zero.mpr hij
      have hij_pos : 0 < ((i - j : Fin k) : ℕ) := Nat.pos_of_ne_zero (fun h => hij_ne0 (Fin.ext h))
      rw [heq1, heq2, Fin.val_sub_one_of_ne_zero hij_ne0]
      omega
    rw [hm_step, Finset.prod_range_succ]
    have hlast_idx : j + 1 + Fin.ofNat k ((i - 1 - j : Fin k) : ℕ) = i := by
      rw [hterm_eq (i - 1 - j)]
      abel
    rw [hlast_idx, ← hji_step, pow_succ]
    ring

private lemma chain_mul_eq_one {k : ℕ} (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain k b * Mchain k b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  set P : ℚ := ∏ t : Fin k, b t
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hb t
  have hsum : ∑ r : Fin k, Achain k b i r * Mchain k b r j =
      b i * Mchain k b i j +
        if h : (i : ℕ) + 1 < k then Mchain k b ⟨(i : ℕ) + 1, h⟩ j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : Achain k b i i * Mchain k b i j = b i * Mchain k b i j := by simp [Achain]
    rw [hdiag]
    congr 1
    by_cases hlt : (i : ℕ) + 1 < k
    · rw [dif_pos hlt]
      let ip : Fin k := ⟨(i : ℕ) + 1, hlt⟩
      have hip_ne : ip ≠ i := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
      rw [Finset.sum_eq_single ip]
      · simp [Achain, ip, hip_ne]
      · intro r hr hrip
        rw [Finset.mem_erase] at hr
        have hr_ne : (r : ℕ) ≠ (i : ℕ) + 1 := fun h => hrip (Fin.ext h)
        simp [Achain, hr.1, hr_ne]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hip_ne, Finset.mem_univ ip⟩) h
    · rw [dif_neg hlt]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_erase] at hr
      have hr_ne : (r : ℕ) ≠ (i : ℕ) + 1 := by have := r.isLt; omega
      simp [Achain, hr.1, hr_ne]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hsec : (if h : (i : ℕ) + 1 < k then Mchain k b ⟨(i : ℕ) + 1, h⟩ i else 0) = 0 := by
      split_ifs with h
      · unfold Mchain
        have hnot : ¬ (⟨(i : ℕ) + 1, h⟩ : Fin k) ≤ i := by
          change ¬ (i : ℕ) + 1 ≤ (i : ℕ); omega
        rw [if_neg hnot]
      · rfl
    rw [hsec, add_zero]
    unfold Mchain
    rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hfilt : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact (@ne_iff_lt_or_gt (Fin k) _ t i).symm
    rw [hfilt]
    have hmul : b i * (∏ t ∈ Finset.univ.erase i, b t) = P :=
      Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)
    calc b i * ((∏ t ∈ Finset.univ.erase i, b t) / P)
        = (b i * ∏ t ∈ Finset.univ.erase i, b t) / P := by ring
      _ = P / P := by rw [hmul]
      _ = 1 := div_self hP
  · rw [if_neg hij]
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · have hi1 : (i : ℕ) + 1 < k := by have := j.isLt; omega
      rw [dif_pos hi1]
      let ip : Fin k := ⟨(i : ℕ) + 1, hi1⟩
      have hip_le : ip ≤ j := by change (i : ℕ) + 1 ≤ (j : ℕ); exact hlt_ij
      unfold Mchain
      rw [if_pos (le_of_lt hlt_ij), if_pos hip_le]
      have hfilt_eq : Finset.univ.filter (fun t : Fin k => t < ip ∨ j < t) =
          insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases h with h1 | h2
          · change (t : ℕ) < (i : ℕ) + 1 at h1
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt' | heq'
            · exact Or.inr (Or.inl hlt')
            · exact Or.inl (Fin.ext heq')
          · exact Or.inr (Or.inr h2)
        · intro h
          rcases h with rfl | h1 | h2
          · exact Or.inl (by change (t : ℕ) < (t : ℕ) + 1; omega)
          · exact Or.inl (lt_trans h1 (by change (i : ℕ) < (i : ℕ) + 1; omega))
          · exact Or.inr h2
      have hi_notMem : i ∉ Finset.univ.filter (fun t : Fin k => t < i ∨ j < t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
        exact ⟨le_rfl, le_of_lt hlt_ij⟩
      rw [hfilt_eq, Finset.prod_insert hi_notMem]
      have hexp : (j : ℕ) - (i : ℕ) = ((j : ℕ) - (ip : ℕ)) + 1 := by
        dsimp [ip]; omega
      rw [hexp, pow_succ]
      ring
    · have hnot1 : ¬ i ≤ j := not_le.mpr hgt_ij
      have hsec : (if h : (i : ℕ) + 1 < k then Mchain k b ⟨(i : ℕ) + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · unfold Mchain
          have hnot2 : ¬ (⟨(i : ℕ) + 1, h⟩ : Fin k) ≤ j := by
            change ¬ (i : ℕ) + 1 ≤ (j : ℕ); omega
          rw [if_neg hnot2]
        · rfl
      rw [hsec, add_zero]
      unfold Mchain
      rw [if_neg hnot1, mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k _ hk b
  constructor
  · intro hden
    exact Matrix.inv_eq_right_inv (loop_mul_eq_one hk b hden)
  · intro hb
    exact Matrix.inv_eq_right_inv (chain_mul_eq_one b hb)
