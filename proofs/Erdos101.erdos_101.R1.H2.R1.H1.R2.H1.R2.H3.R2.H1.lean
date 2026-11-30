import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2
-- Adapted for Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H3.R2.H1 from the merged proof proofs/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3.H3.R2.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
