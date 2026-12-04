import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2

open scoped Classical in
theorem OMA.aux_indep {α β : Type} (f1 f2 : α → β) : ∀ (n : ℕ) (B : Finset α), B.card ≤ n →
    (∀ q : β, (B.filter (fun b => f1 b = q)).card ≤ 3) →
    (∀ q : β, (B.filter (fun b => f2 b = q)).card ≤ 3) →
    ∃ M : Finset α, M ⊆ B ∧ B.card ≤ 5 * M.card ∧
      Set.InjOn f1 (M : Set α) ∧ Set.InjOn f2 (M : Set α) := by
  intro n
  induction n with
  | zero =>
    intro B hB _ _
    refine ⟨∅, Finset.empty_subset _, by omega, ?_, ?_⟩ <;> simp
  | succ n ih =>
    intro B hB h1 h2
    rcases B.eq_empty_or_nonempty with hE | ⟨b, hb⟩
    · refine ⟨∅, Finset.empty_subset _, by rw [hE]; simp, ?_, ?_⟩ <;> simp
    · set A := B.filter (fun x => f1 x = f1 b) with hA
      set C := B.filter (fun x => f2 x = f2 b) with hC
      have hbA : b ∈ A := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have hbC : b ∈ C := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have hN : (A ∪ C).card ≤ 5 := by
        have h := Finset.card_union_add_card_inter A C
        have hi : 1 ≤ (A ∩ C).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hbA, hbC⟩⟩
        have a1 : A.card ≤ 3 := h1 (f1 b)
        have a2 : C.card ≤ 3 := h2 (f2 b)
        omega
      have hNsub : A ∪ C ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbN : b ∈ A ∪ C := Finset.mem_union_left _ hbA
      have hcard : (B \ (A ∪ C)).card + (A ∪ C).card = B.card := Finset.card_sdiff_add_card_eq_card hNsub
      have hpos : 1 ≤ (A ∪ C).card := Finset.card_pos.mpr ⟨b, hbN⟩
      obtain ⟨M, hM, hMc, hi1, hi2⟩ := ih (B \ (A ∪ C)) (by omega)
        (fun q => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (h1 q))
        (fun q => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (h2 q))
      have hbM : b ∉ M := fun h => (Finset.mem_sdiff.mp (hM h)).2 hbN
      have hne1 : ∀ x ∈ M, f1 x ≠ f1 b := by
        intro x hx hEq
        have hxB := Finset.mem_sdiff.mp (hM hx)
        exact hxB.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB.1, hEq⟩))
      have hne2 : ∀ x ∈ M, f2 x ≠ f2 b := by
        intro x hx hEq
        have hxB := Finset.mem_sdiff.mp (hM hx)
        exact hxB.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB.1, hEq⟩))
      refine ⟨insert b M, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb
        · exact (Finset.mem_sdiff.mp (hM hx)).1
      · rw [Finset.card_insert_of_notMem hbM]; omega
      · intro x hx y hy hxy
        rw [Finset.coe_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact absurd hxy.symm (hne1 y hy)
        · exact absurd hxy (hne1 x hx)
        · exact hi1 hx hy hxy
      · intro x hx y hy hxy
        rw [Finset.coe_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact absurd hxy.symm (hne2 y hy)
        · exact absurd hxy (hne2 x hx)
        · exact hi2 hx hy hxy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  intro B f1 f2 h1 h2
  exact OMA.aux_indep f1 f2 B.card B le_rfl (fun q => by convert h1 q) (fun q => by convert h2 q)
