import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H3 := by
  intro A B hAB hle
  have hcard : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hAB
  have hA : A.card ≤ B.card := Finset.card_le_card hAB
  omega
