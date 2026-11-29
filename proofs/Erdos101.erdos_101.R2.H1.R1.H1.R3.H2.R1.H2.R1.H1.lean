import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1
-- Credit: @joffewilliam

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro W B h
  exact Finset.card_sdiff_add_card_eq_card h
