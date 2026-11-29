import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2

/-!
Step `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H2`:
bounding the pairs in `S × S` touching `B` or lying on the diagonal by `(2 * B.card + 1) * S.card`.
-/

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2
-- Credit: @HerbertResearcher

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro S B _
  classical
  have hsub : (S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2) ⊆
      (B ×ˢ S) ∪ (S ×ˢ B) ∪ S.diag := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_diag] at hv ⊢
    rcases hv with ⟨⟨hv1, hv2⟩, h1 | h2 | h12⟩
    · exact Or.inl (Or.inl ⟨h1, hv2⟩)
    · exact Or.inl (Or.inr ⟨hv1, h2⟩)
    · exact Or.inr ⟨hv1, h12⟩
  calc ((S ×ˢ S).filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)).card
      ≤ ((B ×ˢ S) ∪ (S ×ˢ B) ∪ S.diag).card := Finset.card_le_card hsub
    _ ≤ ((B ×ˢ S) ∪ (S ×ˢ B)).card + S.diag.card := Finset.card_union_le _ _
    _ ≤ (B ×ˢ S).card + (S ×ˢ B).card + S.diag.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = B.card * S.card + S.card * B.card + S.card := by
        rw [Finset.card_product, Finset.card_product, Finset.diag_card]
    _ = (2 * B.card + 1) * S.card := by ring
