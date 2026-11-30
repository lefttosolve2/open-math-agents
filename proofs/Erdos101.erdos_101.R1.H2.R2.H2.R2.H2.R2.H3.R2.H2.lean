import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R2

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨card_le_card hX, card_le_card hY, card_le_card hZ⟩
