import FormalConjectures.Wikipedia.DedekindNumber

/-! Binary-encoding bijection between Sperner families on `Fin n` and `k < 2^(2^n)` satisfying
the Kisielewicz bit-inclusion product criterion. -/

open Finset

theorem OMA.solution : type_of% @DedekindNumber.M_eq_kisielewiczFormula := by
  classical
  rw [DedekindNumber.M_eq_M']
  funext n
  have tS (T : Finset ℕ) (m : ℕ) : (∑ i ∈ T, 2 ^ i).testBit m = true ↔ m ∈ T := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  let c (s : Finset (Fin n)) : ℕ := ∑ i ∈ s.map Fin.valEmbedding, 2 ^ i
  have tb_c (s : Finset (Fin n)) (m : ℕ) : (c s).testBit m = true ↔ ∃ x ∈ s, (x : ℕ) = m := by
    rw [tS]; simp
  have c_lt (s : Finset (Fin n)) : c s < 2 ^ n :=
    Nat.geomSum_lt le_rfl fun _ hk => by obtain ⟨x, _, rfl⟩ := mem_map.1 hk; exact x.2
  have c_inj : Function.Injective c :=
    (geomSum_injective (by decide : 2 ≤ 2)).comp (map_injective Fin.valEmbedding)
  have c_sub (s t : Finset (Fin n)) :
      (∀ m, (c s).testBit m = true → (c t).testBit m = true) ↔ s ⊆ t :=
    ⟨fun h x hx => by
        obtain ⟨y, hy, hyx⟩ := (tb_c t x).1 (h x ((tb_c s x).2 ⟨x, hx, rfl⟩))
        rwa [Fin.ext hyx] at hy,
      fun h _ hm => by obtain ⟨x, hx, rfl⟩ := (tb_c s _).1 hm; exact (tb_c t _).2 ⟨x, h hx, rfl⟩⟩
  let φ (A : Finset (Finset (Fin n))) : ℕ := ∑ i ∈ A.image c, 2 ^ i
  have tb_φ (A : Finset (Finset (Fin n))) (m : ℕ) : (φ A).testBit m = true ↔ ∃ s ∈ A, c s = m := by
    rw [tS, mem_image]
  have φ_lt (A : Finset (Finset (Fin n))) : φ A < 2 ^ 2 ^ n :=
    Nat.geomSum_lt le_rfl fun _ hk => by obtain ⟨s, _, rfl⟩ := mem_image.1 hk; exact c_lt s
  let bad (k i j : ℕ) : Prop :=
    k.testBit i = true ∧ k.testBit j = true ∧ ∀ m, i.testBit m = true → j.testBit m = true
  let good (k : ℕ) : Prop := ∀ j ∈ Icc 1 (2 ^ n), ∀ i ∈ range j, ¬ bad k i j
  have hkey (k : ℕ) :
      (∏ j ∈ Icc 1 (2 ^ n), ∏ i ∈ range j,
        (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ range (i.log2 + 1),
          (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
      if good k then 1 else 0 := by
    have hfac (i j : ℕ) :
        (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ range (i.log2 + 1),
          (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
        if bad k i j then 0 else 1 := by
      have hP : (∏ m ∈ range (i.log2 + 1),
          (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
          if ∀ m, i.testBit m = true → j.testBit m = true then 1 else 0 := by
        split_ifs with h
        · exact prod_eq_one fun m _ => by
            have := h m; cases h1 : i.testBit m <;> cases h2 : j.testBit m <;> simp_all
        · push Not at h; obtain ⟨m, h1, h2⟩ := h
          refine prod_eq_zero (i := m) (mem_range.2 ?_) (by simp [h1, h2])
          by_contra hc
          rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
            (Nat.pow_le_pow_right (by decide) (not_lt.1 hc)))] at h1
          simp at h1
      rw [hP]
      split_ifs with h1 h2 <;> cases hb1 : k.testBit i <;> cases hb2 : k.testBit j <;> simp_all [bad]
      grind
    split_ifs with h
    · exact prod_eq_one fun j hj => prod_eq_one fun i hi => by rw [hfac, if_neg (h j hj i hi)]
    · dsimp [good] at h; push Not at h; obtain ⟨j, hj, i, hi, hc⟩ := h
      exact prod_eq_zero hj (prod_eq_zero hi (by rw [hfac, if_pos hc]))
  have good_iff (A : Finset (Finset (Fin n))) : good (φ A) ↔ DedekindNumber.IsSperner A :=
    ⟨fun hg s hs t ht hne hst => by
        have hlt : c s < c t := lt_of_le_of_ne (sum_le_sum_of_subset (map_subset_map.2 hst)) (c_inj.ne hne)
        exact hg (c t) (mem_Icc.2 ⟨by omega, (c_lt t).le⟩) (c s) (mem_range.2 hlt)
          ⟨(tb_φ A _).2 ⟨s, hs, rfl⟩, (tb_φ A _).2 ⟨t, ht, rfl⟩, (c_sub s t).2 hst⟩,
      fun hA _ _ _ hi ⟨h1, h2, h3⟩ => by
        obtain ⟨s, hs, rfl⟩ := (tb_φ A _).1 h1; obtain ⟨t, ht, rfl⟩ := (tb_φ A _).1 h2
        exact hA hs ht (by rintro rfl; simp at hi) ((c_sub s t).1 h3)⟩
  unfold DedekindNumber.M' DedekindNumber.kisielewiczFormula
  rw [Fintype.card_subtype, sum_congr rfl fun k _ => hkey k, sum_boole, Nat.cast_id]
  refine card_bij (fun A _ => φ A)
    (fun A hA => mem_filter.2 ⟨mem_range.2 (φ_lt A), (good_iff A).2 (mem_filter.1 hA).2⟩)
    (fun _ _ _ _ h => image_injective c_inj (geomSum_injective (by decide : 2 ≤ 2) h))
    fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
  rw [mem_range] at hk1
  have hφ : φ (univ.filter fun s => k.testBit (c s) = true) = k := by
    refine Nat.eq_of_testBit_eq fun m => ?_
    by_cases hm : m < 2 ^ n
    · let s : Finset (Fin n) := univ.filter fun x => m.testBit x.1 = true
      have hcs : c s = m := Nat.eq_of_testBit_eq fun j => by
        rw [Bool.eq_iff_iff, tb_c]
        by_cases hj : j < n
        · exact ⟨fun ⟨x, hx, hxj⟩ => hxj ▸ (mem_filter.1 hx).2,
            fun h => ⟨⟨j, hj⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
        · simp [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.1 hj)))]
          intro x _ hxj; omega
      rw [Bool.eq_iff_iff, tb_φ]
      exact ⟨fun ⟨_, hs', he⟩ => he ▸ (mem_filter.1 hs').2,
        fun h => ⟨s, mem_filter.2 ⟨mem_univ _, hcs.symm ▸ h⟩, hcs⟩⟩
    · have hp : 2 ^ 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (not_lt.1 hm)
      rw [Nat.testBit_lt_two_pow (hk1.trans_le hp), Nat.testBit_lt_two_pow ((φ_lt _).trans_le hp)]
  exact ⟨_, mem_filter.2 ⟨mem_univ _, (good_iff _).1 (hφ.symm ▸ hk2)⟩, hφ⟩
