import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H1_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R3.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R3.H1.R1
-- Credit: @theopavlove
-- H1 := ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) → B.card ≤ X.card * Y.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H1_R1.H1 := by
  intro X Y B h
  have hwit : ∀ L ∈ B, ∃ p, p ∈ X ×ˢ Y ∧ line[ℝ, p.1, p.2] = L := by
    intro L hL
    obtain ⟨x, hx, y, hy, hxy⟩ := h L hL
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy.symm⟩
  choose! f hf1 hf2 using hwit
  have hinj : (B : Set _).InjOn f := by
    intro a ha b hb hf
    have h1 := hf2 a ha
    have h2 := hf2 b hb
    rw [hf] at h1
    exact h1.symm.trans h2
  have hbd := Finset.card_le_card_of_injOn f (fun L hL => hf1 L hL) hinj
  rw [Finset.card_product] at hbd
  exact hbd
