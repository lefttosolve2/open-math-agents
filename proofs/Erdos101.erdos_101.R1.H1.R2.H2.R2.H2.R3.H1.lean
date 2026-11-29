import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H1 := by
  intro η _ S W0 W1 W2 W3 hS1 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hd012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  have hd0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hcard : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint d01] at hle
    exact hle
  refine ⟨hcard, ?_⟩
  have hcardR : (W0.card : ℝ) + W1.card + W2.card + W3.card ≤ S.card := by
    exact_mod_cast hcard
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  nlinarith
