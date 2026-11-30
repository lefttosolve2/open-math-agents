import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have hdisj : Disjoint (W1 ∪ W2) W3 := by
    rw [disjoint_union_left]
    exact ⟨h13, h23⟩
  calc
    (W1 ∪ W2 ∪ W3).card = (W1 ∪ W2).card + W3.card := card_union_of_disjoint hdisj
    _ = W1.card + W2.card + W3.card := by rw [card_union_of_disjoint h12, add_assoc]
