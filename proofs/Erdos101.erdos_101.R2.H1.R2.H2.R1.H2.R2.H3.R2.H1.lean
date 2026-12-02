import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2.H1
  intro W1 W2 W3 h12 h13 h23
  have hd : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  first
    | rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint h12]
    | rw [Finset.card_union_eq_card_add_card.mpr hd, Finset.card_union_eq_card_add_card.mpr h12]
