import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have hinter : W1 ∩ W2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h12
  have h12c := Finset.card_union_add_card_inter W1 W2
  rw [hinter, Finset.card_empty, add_zero] at h12c
  have hU3 : Disjoint (W1 ∪ W2) W3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨h13, h23⟩
  have hinter3 : (W1 ∪ W2) ∩ W3 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hU3
  have hUc := Finset.card_union_add_card_inter (W1 ∪ W2) W3
  rw [hinter3, Finset.card_empty, add_zero] at hUc
  rw [hUc, h12c]
