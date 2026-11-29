import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2.H2 :=
  fun _ _ _ _ hX hY hZ => ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
