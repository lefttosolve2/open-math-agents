import OMAStatements.S_mo_241766
import Mathlib

open OMA.S_mo_241766

lemma oma241766_first {α : Type*} (M : Matroid α) (k : ℕ)
    (hB : ∀ B, M.IsBase B → B.Finite ∧ B.ncard = k) (I : Fin k → Set α) :
    (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I := by
  constructor
  · intro hrep J A hA hAsub
    obtain ⟨B, hBase, hAB⟩ := hA.exists_isBase_superset
    obtain ⟨hfin, hcard⟩ := hB B hBase
    obtain ⟨b, hinj, hrange, hmem⟩ := hrep B hBase
    have himg : b '' (J : Set (Fin k)) ⊆ B := by
      rw [← hrange]
      exact Set.image_subset_range _ _
    have hdisj : Disjoint A (b '' (J : Set (Fin k))) := by
      rw [Set.disjoint_left]
      rintro a haA ⟨i, hiJ, rfl⟩
      exact (hAsub haA).2 (Set.mem_iUnion₂.2 ⟨i, Finset.mem_coe.1 hiJ, hmem i⟩)
    have h1 : (A ∪ b '' (J : Set (Fin k))).ncard = A.ncard + (b '' (J : Set (Fin k))).ncard :=
      Set.ncard_union_eq hdisj (hfin.subset hAB) (hfin.subset himg)
    have h2 : (A ∪ b '' (J : Set (Fin k))).ncard ≤ B.ncard :=
      Set.ncard_le_ncard (Set.union_subset hAB himg) hfin
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at h1
    omega
  · intro hrank B hBase
    classical
    obtain ⟨hfin, hcard⟩ := hB B hBase
    let t : Fin k → Finset α := fun i => hfin.toFinset.filter (fun x => x ∈ I i)
    have hall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion t).card := by
      intro s
      have hA : M.Indep (B \ ⋃ i ∈ s, I i) := hBase.indep.subset Set.sdiff_subset
      have hsub : B \ (⋃ i ∈ s, I i) ⊆ M.E \ ⋃ i ∈ s, I i :=
        Set.sdiff_subset_sdiff_left hBase.subset_ground
      have h1 := hrank s _ hA hsub
      have hcov : B ⊆ (B \ ⋃ i ∈ s, I i) ∪ ((s.biUnion t : Finset α) : Set α) := by
        intro x hx
        by_cases hxu : x ∈ ⋃ i ∈ s, I i
        · right
          obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.1 hxu
          exact Finset.mem_coe.2 (Finset.mem_biUnion.2
            ⟨i, his, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hxi⟩⟩)
        · left
          exact ⟨hx, hxu⟩
      have h2 : B.ncard ≤ ((B \ ⋃ i ∈ s, I i) ∪ ((s.biUnion t : Finset α) : Set α)).ncard :=
        Set.ncard_le_ncard hcov ((hfin.subset Set.sdiff_subset).union (Finset.finite_toSet _))
      have h3 := Set.ncard_union_le (B \ ⋃ i ∈ s, I i) ((s.biUnion t : Finset α) : Set α)
      rw [Set.ncard_coe_finset] at h3
      have h4 : s.card ≤ k := by simpa using s.card_le_univ
      omega
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have hfB : ∀ i, f i ∈ B := fun i => hfin.mem_toFinset.1 (Finset.mem_filter.1 (hf i)).1
    have hfI : ∀ i, f i ∈ I i := fun i => (Finset.mem_filter.1 (hf i)).2
    refine ⟨f, And.intro hinj (And.intro ?_ hfI)⟩
    apply Set.eq_of_subset_of_ncard_le _ _ hfin
    · rintro _ ⟨i, rfl⟩
      exact hfB i
    · rw [Set.ncard_range_of_injective hinj, hcard]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hB I hI
  have h1 := oma241766_first M k hB I
  refine ⟨h1, ?_⟩
  constructor
  · intro huniq
    refine ⟨h1.1 (fun B hBase => (huniq B hBase).exists), ?_⟩
    intro B hBase b hb p hp
    obtain ⟨hbinj, hbrange, hbmem⟩ := hb
    have hb' : Represents I B (b ∘ p) :=
      And.intro (hbinj.comp p.injective)
        (And.intro (by rw [p.surjective.range_comp]; exact hbrange) hp)
    have heq : b ∘ p = b :=
      (huniq B hBase).unique hb' (And.intro hbinj (And.intro hbrange hbmem))
    apply Equiv.ext
    intro i
    exact hbinj (congrFun heq i)
  · rintro ⟨hrank, hrigid⟩ B hBase
    obtain ⟨b, hb⟩ := h1.2 hrank B hBase
    refine ⟨b, hb, ?_⟩
    intro b' hb'
    obtain ⟨hbinj, hbrange, hbmem⟩ := hb
    obtain ⟨hbinj', hbrange', hbmem'⟩ := hb'
    have hex : ∀ i, ∃ j, b j = b' i := by
      intro i
      have h3 : b' i ∈ Set.range b := by
        rw [hbrange, ← hbrange']
        exact Set.mem_range_self i
      exact h3
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro i j hij
      apply hbinj'
      rw [← hg i, ← hg j, hij]
    have hgbij := Finite.injective_iff_bijective.1 hginj
    have hp := hrigid B hBase b (And.intro hbinj (And.intro hbrange hbmem))
      (Equiv.ofBijective g hgbij) (by
        intro i
        show b (g i) ∈ I i
        rw [hg i]
        exact hbmem' i)
    funext i
    have h2 : g i = i := by
      have h4 := congrArg (fun q : Equiv.Perm (Fin k) => q i) hp
      simpa using h4
    rw [← hg i, h2]
