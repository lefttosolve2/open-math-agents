import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1

-- Step wp-frankl-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-frankl-conjecture.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ (α : Type) (F : Finset (Set α)),     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →     (∃ A ∈ F, A.Nonempty) →     (∀ S ∈ F, ∀ x y : α, S ≠ {x, y}) →     (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →     ∃ a : α, F.card ≤ 2 * (F.filter (fun A => a ∈ A)).card

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1.H1 := by
  classical
  intro α F hU hne _ hI
  obtain ⟨A0, hA0, hn0⟩ := hne
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (F.filter (fun A => A.Nonempty))
    (fun A => (F.filter (fun B => B ⊆ A)).card) ⟨A0, Finset.mem_filter.2 ⟨hA0, hn0⟩⟩
  rw [Finset.mem_filter] at hA
  obtain ⟨hAF, a, ha⟩ := hA
  have hdisj : ∀ S ∈ F, a ∉ S → S ∩ A = ∅ := by
    intro S hS haS
    by_contra hne
    have hSA : (S ∩ A).Nonempty := Set.nonempty_iff_ne_empty.2 hne
    have h1 := hmin (S ∩ A) (Finset.mem_filter.2 ⟨hI S hS A hAF, hSA⟩)
    have hsub : F.filter (fun B => B ⊆ S ∩ A) ⊂ F.filter (fun B => B ⊆ A) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨A, Finset.mem_filter.2 ⟨hAF, le_refl _⟩, ?_⟩
        intro hm
        rw [Finset.mem_filter] at hm
        exact haS (hm.2 ha).1
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨hB.1, hB.2.trans Set.inter_subset_right⟩
    have := Finset.card_lt_card hsub
    omega
  refine ⟨a, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun B => a ∈ B)
  have hinj : (F.filter (fun B => ¬ a ∈ B)).card ≤ (F.filter (fun B => a ∈ B)).card := by
    apply Finset.card_le_card_of_injOn (fun S => S ∪ A)
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hU S hS.1 A hAF, Or.inr ha⟩
    · intro S hS T hT hST
      rw [Finset.mem_coe, Finset.mem_filter] at hS hT
      have h1 := hdisj S hS.1 hS.2
      have h2 := hdisj T hT.1 hT.2
      simp only at hST
      ext x
      constructor
      · intro hx
        have : x ∈ T ∪ A := hST ▸ Or.inl hx
        rcases this with h | h
        · exact h
        · exact absurd (show x ∈ S ∩ A from ⟨hx, h⟩) (by rw [h1]; exact id)
      · intro hx
        have : x ∈ S ∪ A := hST.symm ▸ Or.inl hx
        rcases this with h | h
        · exact h
        · exact absurd (show x ∈ T ∩ A from ⟨hx, h⟩) (by rw [h2]; exact id)
  omega
