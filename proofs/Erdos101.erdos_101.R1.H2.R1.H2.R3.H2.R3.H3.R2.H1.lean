import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have hpair : (W1 ∪ W2).card = W1.card + W2.card := Finset.card_union_of_disjoint h12
  have hdisj : Disjoint (W1 ∪ W2) W3 := h13.union_left h23
  calc
    (W1 ∪ W2 ∪ W3).card = (W1 ∪ W2).card + W3.card := Finset.card_union_of_disjoint hdisj
    _ = W1.card + W2.card + W3.card := by rw [hpair]
