import OMAStatements.S_mo_219947

private def hasFactor (p q c : ℕ) : Bool :=
  (List.range (p - 1)).any fun i =>
    let a := i + 1
    c % a == 0 && 1 ≤ c / a && c / a < q

private lemma hasFactor_iff (p q c : ℕ) (hc : 1 ≤ c) :
    hasFactor p q c = true ↔ c ∈ OMA.S_mo_219947.prodSet p q := by
  simp only [hasFactor, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, OMA.S_mo_219947.prodSet, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ioo, Prod.exists]
  constructor
  · rintro ⟨i, hi, ⟨hcmod, hge⟩, hlt⟩
    refine ⟨i + 1, c / (i + 1), ⟨⟨Nat.succ_pos i, by omega⟩, ⟨hge, hlt⟩⟩, ?_⟩
    have hdiv := Nat.div_add_mod c (i + 1)
    omega
  · rintro ⟨a, b, ⟨⟨ha1, hap⟩, ⟨hb1, hbq⟩⟩, rfl⟩
    refine ⟨a - 1, by omega, ⟨?_, ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel ha1]; exact Nat.mul_mod_right a b
    · rw [Nat.sub_add_cancel ha1, Nat.mul_div_right b ha1]; exact hb1
    · rw [Nat.sub_add_cancel ha1, Nat.mul_div_right b ha1]; exact hbq

private def countProds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, p, q, lo, hi => if hi ≤ lo then 0 else if hasFactor p q lo then 1 else 0
  | fuel + 1, p, q, lo, hi =>
    if hi ≤ lo then 0
    else if lo + 1 = hi then if hasFactor p q lo then 1 else 0
    else countProds fuel p q lo ((lo + hi) / 2) + countProds fuel p q ((lo + hi) / 2) hi

private lemma countProds_eq (fuel p q lo hi : ℕ) (hfuel : hi - lo ≤ 2 ^ fuel) :
    countProds fuel p q lo hi =
      ((Finset.Ico lo hi).filter (fun c => hasFactor p q c = true)).card := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold countProds
    have hdiff : hi - lo ≤ 1 := by simpa using hfuel
    split_ifs with hle hfac
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.filter_empty, Finset.card_empty]
    · have h1 : lo + 1 = hi := by omega
      subst h1
      rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_pos hfac, Finset.card_singleton]
    · have h1 : lo + 1 = hi := by omega
      subst h1
      rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_neg hfac, Finset.card_empty]
  | succ fuel ih =>
    unfold countProds
    split_ifs with hle h1 hfac
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.filter_empty, Finset.card_empty]
    · subst h1
      rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_pos hfac, Finset.card_singleton]
    · subst h1
      rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_neg hfac, Finset.card_empty]
    · have hlt : lo + 1 < hi := by omega
      have hlm : lo < (lo + hi) / 2 := by omega
      have hmh : (lo + hi) / 2 < hi := by omega
      have h2f : hi - lo ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hfuel
      have hf1 : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by omega
      have hf2 : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by omega
      rw [ih lo ((lo + hi) / 2) hf1, ih ((lo + hi) / 2) hi hf2]
      have hsplit : (Finset.Ico lo hi).filter (fun c => hasFactor p q c = true) =
          (Finset.Ico lo ((lo + hi) / 2)).filter (fun c => hasFactor p q c = true) ∪
          (Finset.Ico ((lo + hi) / 2) hi).filter (fun c => hasFactor p q c = true) := by
        rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico hlm.le hmh.le]
      rw [hsplit, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hc1 hc2
      omega

private def prodCount (p q : ℕ) : ℕ :=
  countProds 9 p q 1 ((p - 1) * (q - 1) + 1)

private lemma prodCount_eq_card {p q : ℕ} (hp : p ≤ 19) (hq : q ≤ 19) :
    prodCount p q = (OMA.S_mo_219947.prodSet p q).card := by
  unfold prodCount
  have hmul_le : (p - 1) * (q - 1) ≤ 18 * 18 := Nat.mul_le_mul (by omega) (by omega)
  rw [countProds_eq 9 p q 1 ((p - 1) * (q - 1) + 1) (by omega)]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hc1, _⟩, hfac⟩
    exact (hasFactor_iff p q c hc1).mp hfac
  · intro hc
    have hmem := hc
    simp only [OMA.S_mo_219947.prodSet, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo,
      Prod.exists] at hmem
    rcases hmem with ⟨a, b, ⟨⟨ha1, hap⟩, ⟨hb1, hbq⟩⟩, rfl⟩
    have hc1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    have hmul : a * b ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨⟨hc1, by omega⟩, (hasFactor_iff p q (a * b) hc1).mpr hc⟩

private def allPairs : List (ℕ × ℕ) :=
  ([2, 3, 5, 7, 11, 13, 17, 19].flatMap fun p =>
    (([2, 3, 5, 7, 11, 13, 17, 19].filter fun q => p ≤ q).map fun q => (p, q)))

private def expected : List ℕ :=
  [1, 2, 4, 6, 10, 12, 16, 18, 3, 6, 9, 15, 18, 24, 27, 9, 15, 24, 29, 38, 44,
   18, 32, 39, 53, 60, 42, 56, 77, 89, 59, 87, 102, 97, 120, 123]

private def checkSlice (lo len : ℕ) : Bool :=
  ((allPairs.zip expected).drop lo |>.take len).all fun pair =>
    (prodCount pair.1.1 pair.1.2) == pair.2

private theorem chk0 : checkSlice 0 6 = true := by decide
private theorem chk1 : checkSlice 6 6 = true := by decide
private theorem chk2 : checkSlice 12 6 = true := by decide
private theorem chk3 : checkSlice 18 6 = true := by decide
private theorem chk4 : checkSlice 24 6 = true := by decide
private theorem chk5a : checkSlice 30 2 = true := by decide
private theorem chk5b : checkSlice 32 2 = true := by decide
private theorem chk5c : checkSlice 34 1 = true := by decide
private theorem chk5d : checkSlice 35 1 = true := by decide

private theorem len_eq : (allPairs.zip expected).length = 36 := by decide

private lemma checkSlice_sound {lo len : ℕ} (h : checkSlice lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → ∀ hklen : k < (allPairs.zip expected).length,
      let item := (allPairs.zip expected)[k]'hklen
      (prodCount item.1.1 item.1.2) = item.2 := by
  intro k hk1 hk2 hklen
  unfold checkSlice at h
  rw [List.all_eq_true] at h
  have hmem : (allPairs.zip expected)[k] ∈ (((allPairs.zip expected).drop lo).take len) := by
    have hidx : k - lo < (((allPairs.zip expected).drop lo).take len).length := by
      simp only [List.length_take, List.length_drop]
      omega
    have heq : (((allPairs.zip expected).drop lo).take len)[k - lo] =
        (allPairs.zip expected)[k] := by
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  have := h _ hmem
  simpa [beq_iff_eq] using this

theorem OMA.solution : type_of% @OMA.S_mo_219947.main := by
  have hall : ∀ k (hk : k < 36),
      let item := (allPairs.zip expected)[k]'(len_eq.symm ▸ hk)
      (prodCount item.1.1 item.1.2) = item.2 := by
    intro k hk
    by_cases h0 : k < 6
    · exact checkSlice_sound chk0 k (by omega) h0 (len_eq.symm ▸ hk)
    · by_cases h1 : k < 12
      · exact checkSlice_sound chk1 k (by omega) h1 (len_eq.symm ▸ hk)
      · by_cases h2 : k < 18
        · exact checkSlice_sound chk2 k (by omega) h2 (len_eq.symm ▸ hk)
        · by_cases h3 : k < 24
          · exact checkSlice_sound chk3 k (by omega) h3 (len_eq.symm ▸ hk)
          · by_cases h4 : k < 30
            · exact checkSlice_sound chk4 k (by omega) h4 (len_eq.symm ▸ hk)
            · by_cases h5 : k < 32
              · exact checkSlice_sound chk5a k (by omega) h5 (len_eq.symm ▸ hk)
              · by_cases h6 : k < 34
                · exact checkSlice_sound chk5b k (by omega) h6 (len_eq.symm ▸ hk)
                · by_cases h7 : k < 35
                  · exact checkSlice_sound chk5c k (by omega) h7 (len_eq.symm ▸ hk)
                  · exact checkSlice_sound chk5d k (by omega) hk (len_eq.symm ▸ hk)
  have hmap : allPairs.map (fun pr => prodCount pr.1 pr.2) = expected := by
    refine List.ext_getElem (by decide) fun k hk1 hk2 => ?_
    have hk36 : k < 36 := by simpa [allPairs] using hk1
    have h := hall k hk36
    simp only [List.getElem_map, List.getElem_zip] at h ⊢
    exact h
  have hLHS : ([2, 3, 5, 7, 11, 13, 17, 19].flatMap fun p =>
      (([2, 3, 5, 7, 11, 13, 17, 19].filter fun q => p ≤ q).map fun q =>
        (OMA.S_mo_219947.prodSet p q).card)) =
      allPairs.map (fun pr => prodCount pr.1 pr.2) := by
    unfold allPairs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    have hp19 : p ≤ 19 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    have hq19 : q ≤ 19 := by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    exact (prodCount_eq_card hp19 hq19).symm
  rw [hLHS, hmap]
  rfl
