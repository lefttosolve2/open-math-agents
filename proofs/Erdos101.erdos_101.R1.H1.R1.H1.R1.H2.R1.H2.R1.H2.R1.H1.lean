import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have hU : Disjoint (W1 ∪ W2) W3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨h13, h23⟩
  rw [Finset.card_union_of_disjoint hU, Finset.card_union_of_disjoint h12]
