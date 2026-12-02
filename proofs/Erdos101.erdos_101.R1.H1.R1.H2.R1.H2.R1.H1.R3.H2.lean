import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib



theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro U V
  exact Finset.card_product U V
