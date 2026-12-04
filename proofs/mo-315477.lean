import OMAStatements.S_mo_315477

namespace OMA.S_mo_315477

private lemma adjacent_corner_iff {m n : ℕ} (y : Grid m n) :
    Adjacent ((⟨0, by omega⟩, ⟨0, by omega⟩) : Grid m n) y ↔
      y = (⟨0, by omega⟩, ⟨1, by omega⟩) ∨ y = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · left
      exact Prod.ext h1.symm (Fin.ext h2.symm)
    · dsimp at h2; omega
    · right
      exact Prod.ext (Fin.ext h2.symm) h1.symm
    · dsimp at h2; omega
  · rintro (rfl | rfl)
    · left; exact ⟨rfl, Or.inl rfl⟩
    · right; exact ⟨rfl, Or.inl rfl⟩

private lemma main_proof : ∀ m n k : ℕ,
    (evenSubsets m n (k + 2)).card ≤
      Nat.choose ((m + 2) * (n + 2)) (k + 2) -
        2 * Nat.choose ((m + 2) * (n + 2) - 3) k := by
  classical
  intro m n k
  let c : Grid m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let a : Grid m n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let b : Grid m n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hca : c ≠ a := fun h => by
    have := congrArg (fun p : Grid m n => p.2.val) h
    dsimp only [c, a] at this; omega
  have hcb : c ≠ b := fun h => by
    have := congrArg (fun p : Grid m n => p.1.val) h
    dsimp only [c, b] at this; omega
  have hab : a ≠ b := fun h => by
    have := congrArg (fun p : Grid m n => p.1.val) h
    dsimp only [a, b] at this; omega
  let T : Finset (Grid m n) := {c, a, b}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp [hca, hcb]
  let R : Finset (Grid m n) := Finset.univ \ T
  have hRcard : R.card = (m + 2) * (n + 2) - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hTcard]
  let U := (Finset.univ : Finset (Grid m n)).powersetCard (k + 2)
  have hUcard : U.card = Nat.choose ((m + 2) * (n + 2)) (k + 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let B₁ := (R.powersetCard k).image (fun t => insert c (insert a t))
  let B₂ := (R.powersetCard k).image (fun t => insert c (insert b t))
  have hB₁_card : B₁.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard, hRcard]
    intro t₁ ht₁ t₂ ht₂ heq
    have hsub₁ : t₁ ⊆ R := (Finset.mem_powersetCard.mp ht₁).1
    have hsub₂ : t₂ ⊆ R := (Finset.mem_powersetCard.mp ht₂).1
    have hnot : ∀ t, t ⊆ R → c ∉ t ∧ a ∉ t := fun t ht =>
      ⟨fun h => (Finset.mem_sdiff.mp (ht h)).2 (by simp [T]),
       fun h => (Finset.mem_sdiff.mp (ht h)).2 (by simp [T])⟩
    have hc₁ := (hnot t₁ hsub₁).1
    have ha₁ := (hnot t₁ hsub₁).2
    have hc₂ := (hnot t₂ hsub₂).1
    have ha₂ := (hnot t₂ hsub₂).2
    ext x
    have hx := congrArg (fun s : Finset (Grid m n) => x ∈ s) heq
    simp only [Finset.mem_insert] at hx
    by_cases hxc : x = c
    · subst hxc; simp [hc₁, hc₂]
    · by_cases hxa : x = a
      · subst hxa; simp [ha₁, ha₂]
      · simpa [hxc, hxa] using hx
  have hB₂_card : B₂.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard, hRcard]
    intro t₁ ht₁ t₂ ht₂ heq
    have hsub₁ : t₁ ⊆ R := (Finset.mem_powersetCard.mp ht₁).1
    have hsub₂ : t₂ ⊆ R := (Finset.mem_powersetCard.mp ht₂).1
    have hnot : ∀ t, t ⊆ R → c ∉ t ∧ b ∉ t := fun t ht =>
      ⟨fun h => (Finset.mem_sdiff.mp (ht h)).2 (by simp [T]),
       fun h => (Finset.mem_sdiff.mp (ht h)).2 (by simp [T])⟩
    have hc₁ := (hnot t₁ hsub₁).1
    have hb₁ := (hnot t₁ hsub₁).2
    have hc₂ := (hnot t₂ hsub₂).1
    have hb₂ := (hnot t₂ hsub₂).2
    ext x
    have hx := congrArg (fun s : Finset (Grid m n) => x ∈ s) heq
    simp only [Finset.mem_insert] at hx
    by_cases hxc : x = c
    · subst hxc; simp [hc₁, hc₂]
    · by_cases hxb : x = b
      · subst hxb; simp [hb₁, hb₂]
      · simpa [hxc, hxb] using hx
  have hB₁_sub : B₁ ⊆ U := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rcases Finset.mem_powersetCard.mp ht with ⟨htR, htcard⟩
    have hc : c ∉ t := fun h => (Finset.mem_sdiff.mp (htR h)).2 (by simp [T])
    have ha : a ∉ t := fun h => (Finset.mem_sdiff.mp (htR h)).2 (by simp [T])
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hca, hc]), Finset.card_insert_of_notMem ha, htcard]
  have hB₂_sub : B₂ ⊆ U := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rcases Finset.mem_powersetCard.mp ht with ⟨htR, htcard⟩
    have hc : c ∉ t := fun h => (Finset.mem_sdiff.mp (htR h)).2 (by simp [T])
    have hb : b ∉ t := fun h => (Finset.mem_sdiff.mp (htR h)).2 (by simp [T])
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hcb, hc]), Finset.card_insert_of_notMem hb, htcard]
  have hE_sub : evenSubsets m n (k + 2) ⊆ U := Finset.filter_subset _ _
  have hdisj_12 : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨t₂, ht₂, heq⟩
    have ht₁R : t₁ ⊆ R := (Finset.mem_powersetCard.mp ht₁).1
    have hb_in : b ∈ insert c (insert a t₁) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert] at hb_in
    rcases hb_in with h | h | h
    · exact hcb h.symm
    · exact hab h.symm
    · exact (Finset.mem_sdiff.mp (ht₁R h)).2 (by simp [T])
  have hadj : ∀ y : Grid m n, Adjacent c y ↔ y = a ∨ y = b := adjacent_corner_iff
  have hdisj_E1 : Disjoint (evenSubsets m n (k + 2)) B₁ := by
    rw [Finset.disjoint_left]
    intro s hsE hs₁
    rcases Finset.mem_image.mp hs₁ with ⟨t, ht, rfl⟩
    have htR : t ⊆ R := (Finset.mem_powersetCard.mp ht).1
    have hev : ∀ x ∈ insert c (insert a t), Even ((insert c (insert a t)).filter (Adjacent x)).card := by
      have hmem := (Finset.mem_filter.mp hsE).2
      simpa using hmem
    have hce := hev c (Finset.mem_insert_self _ _)
    have hfilt : (insert c (insert a t)).filter (Adjacent c) = {a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hadj]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rfl
        · rcases hy with h | h | h
          · exact (hcb h.symm).elim
          · exact (hab h.symm).elim
          · exact ((Finset.mem_sdiff.mp (htR h)).2 (by simp [T])).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    rw [hfilt, Finset.card_singleton] at hce
    exact absurd hce (by decide)
  have hdisj_E2 : Disjoint (evenSubsets m n (k + 2)) B₂ := by
    rw [Finset.disjoint_left]
    intro s hsE hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, ht, rfl⟩
    have htR : t ⊆ R := (Finset.mem_powersetCard.mp ht).1
    have hev : ∀ x ∈ insert c (insert b t), Even ((insert c (insert b t)).filter (Adjacent x)).card := by
      have hmem := (Finset.mem_filter.mp hsE).2
      simpa using hmem
    have hce := hev c (Finset.mem_insert_self _ _)
    have hfilt : (insert c (insert b t)).filter (Adjacent c) = {b} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hadj]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rcases hy with h | h | h
          · exact (hca h.symm).elim
          · exact (hab h).elim
          · exact ((Finset.mem_sdiff.mp (htR h)).2 (by simp [T])).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
    rw [hfilt, Finset.card_singleton] at hce
    exact absurd hce (by decide)
  have hle : (evenSubsets m n (k + 2) ∪ (B₁ ∪ B₂)).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset hE_sub (Finset.union_subset hB₁_sub hB₂_sub))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_E1, hdisj_E2⟩),
    Finset.card_union_of_disjoint hdisj_12, hB₁_card, hB₂_card, hUcard] at hle
  omega

end OMA.S_mo_315477

theorem OMA.solution : type_of% @OMA.S_mo_315477.main :=
  OMA.S_mo_315477.main_proof
