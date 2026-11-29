import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1

-- Step opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction opg-frankls-union-closed-sets-conjecture.R1.H2.R1
-- Credit: @josusanmartin
-- In a union and intersection closed family let B be the least member and A a minimal member other than B; for x in A minus B, the map S to S union A is injective from members missing x to members containing x.

lemma oma_sub {α : Type} [DecidableEq α] (S T A B : Finset α) (h : S ∪ A = T ∪ A)
    (hS : S ∩ A = B) (hT : T ∩ A = B) : S ⊆ T := by
  intro y hy
  by_cases hyA : y ∈ A
  · have h1 : y ∈ S ∩ A := Finset.mem_inter.mpr ⟨hy, hyA⟩
    rw [hS, ← hT] at h1
    exact (Finset.mem_inter.mp h1).1
  · have h1 : y ∈ S ∪ A := Finset.mem_union_left _ hy
    rw [h] at h1
    rcases Finset.mem_union.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hyA

lemma oma_frankl {α : Type} [DecidableEq α] (F : Finset (Finset α)) (hne : ∃ A ∈ F, A.Nonempty)
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) :
    ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨A0, hA0, hA0n⟩ := hne
  obtain ⟨B, hB, hBmin⟩ := F.exists_min_image Finset.card ⟨A0, hA0⟩
  have hBsub : ∀ S ∈ F, B ⊆ S := by
    intro S hS
    have h1 := hI B hB S hS
    have h2 := hBmin _ h1
    have h4 : B ∩ S = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h2
    rw [← h4]
    exact Finset.inter_subset_right
  by_cases hF : ∃ A ∈ F, A ≠ B
  · have hne' : (F.filter (fun A => A ≠ B)).Nonempty := by
      obtain ⟨A, hA, hAB⟩ := hF
      exact ⟨A, Finset.mem_filter.mpr ⟨hA, hAB⟩⟩
    obtain ⟨A, hA', hAmin⟩ := (F.filter (fun A => A ≠ B)).exists_min_image Finset.card hne'
    obtain ⟨hA, hAB⟩ := Finset.mem_filter.mp hA'
    have hBA : B ⊆ A := hBsub A hA
    have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, fun h => hAB h.symm⟩
    obtain ⟨x, hxA, hxB⟩ := Finset.exists_of_ssubset hss
    refine ⟨x, ?_⟩
    have key : ∀ S ∈ F, x ∉ S → S ∩ A = B := by
      intro S hS hx
      by_contra hne2
      have h1 := hI S hS A hA
      have h2 := hAmin (S ∩ A) (Finset.mem_filter.mpr ⟨h1, hne2⟩)
      have h3 : S ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right h2
      rw [← h3] at hxA
      exact hx (Finset.mem_inter.mp hxA).1
    have hinj : (F.filter (fun S => x ∉ S)).card ≤ (F.filter (fun S => x ∈ S)).card := by
      apply Finset.card_le_card_of_injOn (fun S => S ∪ A)
      · intro S hS
        try simp only [Finset.mem_coe] at hS ⊢
        obtain ⟨hS1, _⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_filter.mpr ⟨hU S hS1 A hA, Finset.mem_union_right _ hxA⟩
      · intro S hS T hT hST
        try simp only [Finset.mem_coe] at hS hT
        obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        have e1 := key S hS1 hS2
        have e2 := key T hT1 hT2
        have hST' : S ∪ A = T ∪ A := hST
        exact Finset.Subset.antisymm (oma_sub S T A B hST' e1 e2) (oma_sub T S A B hST'.symm e2 e1)
    have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun S => x ∈ S)
    omega
  · push_neg at hF
    obtain ⟨x, hx⟩ := hA0n
    refine ⟨x, ?_⟩
    have hA0B : A0 = B := hF A0 hA0
    have hall : F.filter (fun A => x ∈ A) = F := by
      apply Finset.filter_true_of_mem
      intro S hS
      rw [hF S hS, ← hA0B]
      exact hx
    rw [hall]
    omega

theorem OMA.solution : OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F hne hU _ hI
  exact oma_frankl F hne hU hI
