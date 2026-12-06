import OMAStatements.S_mo_315477

/-!
# Proof of OMA.S_mo_315477.main

Proves `(evenSubsets m n (k + 2)).card ≤ choose ((m + 2) * (n + 2)) (k + 2) - 2 * choose ((m + 2) * (n + 2) - 3) k`
by counting two disjoint families of `(k + 2)`-subsets containing the corner `(0, 0)` and
exactly one of its two grid neighbors `(0, 1)` or `(1, 0)`, so the corner has odd degree `1`.
-/

namespace OMA.P_mo_315477

open OMA.S_mo_315477

private def v₀ {m n : ℕ} : Grid m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
private def v₁ {m n : ℕ} : Grid m n := (⟨0, by omega⟩, ⟨1, by omega⟩)
private def v₂ {m n : ℕ} : Grid m n := (⟨1, by omega⟩, ⟨0, by omega⟩)

private lemma v₀_ne_v₁ {m n : ℕ} : (v₀ : Grid m n) ≠ v₁ := by
  intro h
  have := congrArg (fun p : Grid m n => p.2.val) h
  simp [v₀, v₁] at this

private lemma v₀_ne_v₂ {m n : ℕ} : (v₀ : Grid m n) ≠ v₂ := by
  intro h
  have := congrArg (fun p : Grid m n => p.1.val) h
  simp [v₀, v₂] at this

private lemma v₁_ne_v₂ {m n : ℕ} : (v₁ : Grid m n) ≠ v₂ := by
  intro h
  have := congrArg (fun p : Grid m n => p.1.val) h
  simp [v₁, v₂] at this

private lemma adjacent_v₀_iff {m n : ℕ} (y : Grid m n) :
    Adjacent (v₀ : Grid m n) y ↔ y = v₁ ∨ y = v₂ := by
  unfold Adjacent v₀ v₁ v₂
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · left; ext <;> [exact congrArg Fin.val h1 |>.symm; simpa using h2.symm]
    · simp at h2
    · right; ext <;> [simpa using h2.symm; exact congrArg Fin.val h1 |>.symm]
    · simp at h2
  · rintro (rfl | rfl)
    · left; exact ⟨rfl, Or.inl rfl⟩
    · right; exact ⟨rfl, Or.inl rfl⟩

private lemma rest_card (m n : ℕ) :
    (((Finset.univ : Finset (Grid m n)).erase v₀).erase v₁ |>.erase v₂).card =
      (m + 2) * (n + 2) - 3 := by
  have h0 : (v₀ : Grid m n) ∈ (Finset.univ : Finset (Grid m n)) := Finset.mem_univ _
  have h1 : (v₁ : Grid m n) ∈ (Finset.univ : Finset (Grid m n)).erase v₀ :=
    Finset.mem_erase.mpr ⟨v₀_ne_v₁.symm, Finset.mem_univ _⟩
  have h2 : (v₂ : Grid m n) ∈ ((Finset.univ : Finset (Grid m n)).erase v₀).erase v₁ :=
    Finset.mem_erase.mpr ⟨v₁_ne_v₂.symm, Finset.mem_erase.mpr ⟨v₀_ne_v₂.symm, Finset.mem_univ _⟩⟩
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem main : ∀ m n k : ℕ,
    (evenSubsets m n (k + 2)).card ≤
      Nat.choose ((m + 2) * (n + 2)) (k + 2) -
        2 * Nat.choose ((m + 2) * (n + 2) - 3) k := by
  intro m n k
  classical
  let rest : Finset (Grid m n) :=
    (((Finset.univ : Finset (Grid m n)).erase v₀).erase v₁).erase v₂
  have hv₀_rest : (v₀ : Grid m n) ∉ rest := by
    simp [rest]
  have hv₁_rest : (v₁ : Grid m n) ∉ rest := by
    simp [rest]
  have hv₂_rest : (v₂ : Grid m n) ∉ rest := by
    simp [rest]
  let f₁ : Finset (Grid m n) → Finset (Grid m n) := fun t => insert v₀ (insert v₁ t)
  let f₂ : Finset (Grid m n) → Finset (Grid m n) := fun t => insert v₀ (insert v₂ t)
  let bad₁ : Finset (Finset (Grid m n)) := (rest.powersetCard k).image f₁
  let bad₂ : Finset (Finset (Grid m n)) := (rest.powersetCard k).image f₂
  have bad_injOn : ∀ {w : Grid m n}, w ≠ v₀ → w ∉ rest →
      Set.InjOn (fun t : Finset (Grid m n) => insert v₀ (insert w t)) (rest.powersetCard k) := by
    intro w hwv hwr t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at ht₁ ht₂
    have hv01 : (v₀ : Grid m n) ∉ insert w t₁ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwv.symm, fun h => hv₀_rest (ht₁.1 h)⟩
    have hv02 : (v₀ : Grid m n) ∉ insert w t₂ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwv.symm, fun h => hv₀_rest (ht₂.1 h)⟩
    have h1 : insert w t₁ = insert w t₂ := by
      have := congrArg (fun s => Finset.erase s v₀) heq
      simpa [Finset.erase_insert hv01, Finset.erase_insert hv02] using this
    have hw1 : w ∉ t₁ := fun h => hwr (ht₁.1 h)
    have hw2 : w ∉ t₂ := fun h => hwr (ht₂.1 h)
    have := congrArg (fun s => Finset.erase s w) h1
    simpa [Finset.erase_insert hw1, Finset.erase_insert hw2] using this
  have hf₁_inj : Set.InjOn f₁ (rest.powersetCard k) := bad_injOn v₀_ne_v₁.symm hv₁_rest
  have hf₂_inj : Set.InjOn f₂ (rest.powersetCard k) := bad_injOn v₀_ne_v₂.symm hv₂_rest
  have hbad₁_card : bad₁.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn hf₁_inj, Finset.card_powersetCard, rest_card]
  have hbad₂_card : bad₂.card = Nat.choose ((m + 2) * (n + 2) - 3) k := by
    rw [Finset.card_image_of_injOn hf₂_inj, Finset.card_powersetCard, rest_card]
  have bad_sub : ∀ {w : Grid m n}, w ≠ v₀ → w ∉ rest →
      (rest.powersetCard k).image (fun t => insert v₀ (insert w t)) ⊆
        (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro w hwv hwr s hs
    rw [Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    have hwt : w ∉ t := fun h => hwr (ht.1 h)
    have hv0wt : (v₀ : Grid m n) ∉ insert w t := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwv.symm, fun h => hv₀_rest (ht.1 h)⟩
    simp [Finset.card_insert_of_notMem hv0wt, Finset.card_insert_of_notMem hwt, ht.2]
  have hbad₁_sub : bad₁ ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) :=
    bad_sub v₀_ne_v₁.symm hv₁_rest
  have hbad₂_sub : bad₂ ⊆ (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) :=
    bad_sub v₀_ne_v₂.symm hv₂_rest
  have heven_sub : evenSubsets m n (k + 2) ⊆
      (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) := by
    intro s hs
    unfold evenSubsets at hs
    exact (Finset.mem_filter.mp hs).1
  have hdisj_12 : Disjoint bad₁ bad₂ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_image] at hs1 hs2
    obtain ⟨t₁, _, rfl⟩ := hs1
    obtain ⟨t₂, ht₂, heq⟩ := hs2
    have hv1_in : (v₁ : Grid m n) ∈ f₁ t₁ := by simp [f₁]
    rw [← heq] at hv1_in
    simp [f₂, v₀_ne_v₁.symm, v₁_ne_v₂] at hv1_in
    exact hv₁_rest ((Finset.mem_powersetCard.mp ht₂).1 hv1_in)
  have hdisj_e1 : Disjoint (evenSubsets m n (k + 2)) bad₁ := by
    rw [Finset.disjoint_left]
    intro s hse hs1
    rw [Finset.mem_image] at hs1
    obtain ⟨t, ht, rfl⟩ := hs1
    unfold evenSubsets at hse
    have hev := (Finset.mem_filter.mp hse).2 v₀ (by simp [f₁])
    have hfilt : (f₁ t).filter (Adjacent (v₀ : Grid m n)) = {v₁} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, adjacent_v₀_iff]
      constructor
      · rintro ⟨hy_in, rfl | rfl⟩
        · rfl
        · simp [f₁, v₀_ne_v₂.symm, v₁_ne_v₂.symm] at hy_in
          exact absurd ((Finset.mem_powersetCard.mp ht).1 hy_in) hv₂_rest
      · rintro rfl
        exact ⟨by simp [f₁], Or.inl rfl⟩
    have : ((f₁ t).filter (Adjacent (v₀ : Grid m n))).card = 1 := by simp [hfilt]
    rw [this] at hev
    exact Nat.not_even_one hev
  have hdisj_e2 : Disjoint (evenSubsets m n (k + 2)) bad₂ := by
    rw [Finset.disjoint_left]
    intro s hse hs2
    rw [Finset.mem_image] at hs2
    obtain ⟨t, ht, rfl⟩ := hs2
    unfold evenSubsets at hse
    have hev := (Finset.mem_filter.mp hse).2 v₀ (by simp [f₂])
    have hfilt : (f₂ t).filter (Adjacent (v₀ : Grid m n)) = {v₂} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, adjacent_v₀_iff]
      constructor
      · rintro ⟨hy_in, rfl | rfl⟩
        · simp [f₂, v₀_ne_v₁.symm, v₁_ne_v₂] at hy_in
          exact absurd ((Finset.mem_powersetCard.mp ht).1 hy_in) hv₁_rest
        · rfl
      · rintro rfl
        exact ⟨by simp [f₂], Or.inr rfl⟩
    have : ((f₂ t).filter (Adjacent (v₀ : Grid m n))).card = 1 := by simp [hfilt]
    rw [this] at hev
    exact Nat.not_even_one hev
  have hunion_sub : evenSubsets m n (k + 2) ∪ (bad₁ ∪ bad₂) ⊆
      (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) :=
    Finset.union_subset heven_sub (Finset.union_subset hbad₁_sub hbad₂_sub)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_e1, hdisj_e2⟩),
    Finset.card_union_of_disjoint hdisj_12, hbad₁_card, hbad₂_card,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hcard_le
  omega

end OMA.P_mo_315477

theorem OMA.solution : type_of% @OMA.S_mo_315477.main :=
  OMA.P_mo_315477.main
