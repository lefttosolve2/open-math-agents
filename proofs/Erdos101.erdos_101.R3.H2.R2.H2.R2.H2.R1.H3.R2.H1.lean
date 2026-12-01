import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2

open Finset

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have h : Disjoint (W1 ∪ W2) W3 := disjoint_union_left.mpr ⟨h13, h23⟩
  rw [card_union_of_disjoint h, card_union_of_disjoint h12]
