import OMAReductions.R_wp_frankl_conjecture_R2

-- Credit: @dogaozden

theorem OMA.R_wp_frankl_conjecture_R2.H1_holds : OMA.R_wp_frankl_conjecture_R2.H1 := by
  intro α F hU _ hs
  classical
  obtain ⟨x, hx⟩ := hs
  refine ⟨x, ?_⟩
  have h1 : (F.filter (fun A : Set α => x ∈ A)).card + (F.filter (fun A : Set α => x ∉ A)).card = F.card := by
    first
    | exact Finset.card_filter_add_card_filter_not _
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
    | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg F F _),
          Finset.filter_union_filter_neg_eq])
  have hinj : (F.filter (fun A : Set α => x ∉ A)).card ≤ (F.filter (fun A : Set α => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A : Set α => A ∪ {x})
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_coe] at hA ⊢
      exact ⟨hU A hA.1 {x} hx, Or.inr rfl⟩
    · intro A hA B hB hAB
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_coe] at hA hB
      ext y
      have hy := congrArg (fun S : Set α => y ∈ S) hAB
      simp only [Set.mem_union, Set.mem_singleton_iff] at hy
      by_cases hyx : y = x
      · subst hyx
        exact ⟨fun h => absurd h hA.2, fun h => absurd h hB.2⟩
      · simpa [hyx] using hy
  convert (by omega : F.card ≤ 2 * (F.filter (fun A : Set α => x ∈ A)).card)
