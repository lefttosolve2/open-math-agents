import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R2

-- Shorter proof: ported from the twin step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R2.H1 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
