import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3_H3_R2.H2 :=
  fun _ _ _ _ a b c => ⟨Finset.card_le_card a, Finset.card_le_card b, Finset.card_le_card c⟩
