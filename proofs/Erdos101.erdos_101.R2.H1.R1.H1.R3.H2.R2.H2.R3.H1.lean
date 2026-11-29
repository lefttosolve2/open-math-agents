import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R3.H1 := by
  intro I f M h
  have := Finset.sum_le_card_nsmul I f M h
  simpa [smul_eq_mul, mul_comm] using this
