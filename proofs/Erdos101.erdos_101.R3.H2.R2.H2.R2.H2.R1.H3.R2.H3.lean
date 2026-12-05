import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2
-- Adapted from the accepted proof proofs/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R2.H3.lean (identical hypothesis text).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 s1 t hh3 ht
  linear_combination hh3 - ht
