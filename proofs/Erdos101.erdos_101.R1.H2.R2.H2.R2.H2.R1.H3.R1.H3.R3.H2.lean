import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R3

-- Shorter proof: ported from the twin step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R3.H2 (identical hypothesis statement).
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R3.H2 := by
  intro S A hA
  exact OMA.R_Erdos101_erdos_101_R1.pair_bound hA
