import OMAStatements.S_mo_315477

namespace OMA.P_mo_315477

open OMA.S_mo_315477

theorem solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  let c : Grid m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let r : Grid m n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let d : Grid m n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hcr : c ≠ r := by intro h; have := congrArg (fun p : Grid m n => p.2.val) h; simp [c, r] at this
  have hcd : c ≠ d := by intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [c, d] at this
  have hrd : r ≠ d := by intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [r, d] at this
  have hadj_c : ∀ y : Grid m n, Adjacent c y ↔ y = r ∨ y = d := by
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [Adjacent, c, r, d, Prod.mk.injEq, Fin.ext_iff]
    omega
  let U : Finset (Grid m n) := Finset.univ \ {c, r, d}
  have hU_card : U.card = (m + 2) * (n + 2) - 3 := by
    have hsub : ({c, r, d} : Finset (Grid m n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub]
    have hcard3 : ({c, r, d} : Finset (Grid m n)).card = 3 := by
      simp [hcr, hcd, hrd]
    rw [hcard3, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- Two disjoint families of bad (k+2)-subsets:
  -- A = { insert c (insert r t) | t ∈ U.powersetCard k }
  -- B = { insert c (insert d t) | t ∈ U.powersetCard k }
  let fA : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert r t)
  let fB : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert d t)
  let A : Finset (Finset (Grid m n)) := (U.powersetCard k).image fA
  let B : Finset (Finset (Grid m n)) := (U.powersetCard k).image fB
  have hA_card : A.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, hU_card]
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : t₁ ⊆ U := (Finset.mem_powersetCard.mp ht₁).1
      have h2 : t₂ ⊆ U := (Finset.mem_powersetCard.mp ht₂).1
      ext x
      have hx_iff : ∀ t ⊆ U, x ∈ t ↔ x ∈ insert c (insert r t) ∧ x ≠ c ∧ x ≠ r := by
        intro t ht
        constructor
        · intro hx
          have hxU := Finset.mem_sdiff.mp (ht hx)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
          exact ⟨by simp [hx], hxU.2.1, hxU.2.2.1⟩
        · rintro ⟨hx, hxc, hxr⟩
          simp [hxc, hxr] at hx
          exact hx
      dsimp only [fA] at h
      rw [hx_iff t₁ h1, hx_iff t₂ h2, h]
  have hB_card : B.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, hU_card]
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : t₁ ⊆ U := (Finset.mem_powersetCard.mp ht₁).1
      have h2 : t₂ ⊆ U := (Finset.mem_powersetCard.mp ht₂).1
      ext x
      have hx_iff : ∀ t ⊆ U, x ∈ t ↔ x ∈ insert c (insert d t) ∧ x ≠ c ∧ x ≠ d := by
        intro t ht
        constructor
        · intro hx
          have hxU := Finset.mem_sdiff.mp (ht hx)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
          exact ⟨by simp [hx], hxU.2.1, hxU.2.2.2⟩
        · rintro ⟨hx, hxc, hxd⟩
          simp [hxc, hxd] at hx
          exact hx
      dsimp only [fB] at h
      rw [hx_iff t₁ h1, hx_iff t₂ h2, h]
  have hA_sub : A ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    obtain ⟨htU, ht_card⟩ := Finset.mem_powersetCard.mp ht
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hc_not : c ∉ insert r t := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hcr, fun hct => ?_⟩
      have := (Finset.mem_sdiff.mp (htU hct)).2
      simp at this
    have hr_not : r ∉ t := fun hrt => by
      have := (Finset.mem_sdiff.mp (htU hrt)).2
      simp at this
    simp [fA, Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hr_not, ht_card]
  have hB_sub : B ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    obtain ⟨htU, ht_card⟩ := Finset.mem_powersetCard.mp ht
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hc_not : c ∉ insert d t := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hcd, fun hct => ?_⟩
      have := (Finset.mem_sdiff.mp (htU hct)).2
      simp at this
    have hd_not : d ∉ t := fun hdt => by
      have := (Finset.mem_sdiff.mp (htU hdt)).2
      simp at this
    simp [fB, Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hd_not, ht_card]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    rcases Finset.mem_image.mp hsA with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hsB with ⟨t₂, ht₂, heq⟩
    have hr_in : r ∈ fA t₁ := by simp [fA]
    rw [← heq] at hr_in
    simp only [fB, Finset.mem_insert, hrd, hcr.symm, false_or] at hr_in
    have := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp ht₂).1 hr_in)).2
    simp at this
  have hEA_disj : Disjoint (evenSubsets m n (k + 2)) A := by
    rw [Finset.disjoint_left]
    intro s hsE hsA
    rcases Finset.mem_image.mp hsA with ⟨t, ht, rfl⟩
    have heven := (Finset.mem_filter.mp hsE).2 c (by simp [fA])
    have hfilt : (fA t).filter (Adjacent c) = {r} := by
      ext y
      simp only [Finset.mem_filter, hadj_c, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rfl
        · exfalso
          simp only [fA, Finset.mem_insert, hcd.symm, hrd.symm, false_or] at hy
          have := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp ht).1 hy)).2
          simp at this
      · rintro rfl
        exact ⟨by simp [fA], Or.inl rfl⟩
    rw [hfilt, Finset.card_singleton] at heven
    exact Nat.not_even_one heven
  have hEB_disj : Disjoint (evenSubsets m n (k + 2)) B := by
    rw [Finset.disjoint_left]
    intro s hsE hsB
    rcases Finset.mem_image.mp hsB with ⟨t, ht, rfl⟩
    have heven := (Finset.mem_filter.mp hsE).2 c (by simp [fB])
    have hfilt : (fB t).filter (Adjacent c) = {d} := by
      ext y
      simp only [Finset.mem_filter, hadj_c, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · exfalso
          simp only [fB, Finset.mem_insert, hcr.symm, hrd, false_or] at hy
          have := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp ht).1 hy)).2
          simp at this
        · rfl
      · rintro rfl
        exact ⟨by simp [fB], Or.inr rfl⟩
    rw [hfilt, Finset.card_singleton] at heven
    exact Nat.not_even_one heven
  have hE_sub : evenSubsets m n (k + 2) ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) :=
    Finset.filter_subset _ _
  have hunion_sub : evenSubsets m n (k + 2) ∪ (A ∪ B) ⊆
      (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) :=
    Finset.union_subset hE_sub (Finset.union_subset hA_sub hB_sub)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hEA_disj, hEB_disj⟩),
    Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_le
  omega

end OMA.P_mo_315477

theorem OMA.solution : type_of% @OMA.S_mo_315477.main :=
  OMA.P_mo_315477.solution
