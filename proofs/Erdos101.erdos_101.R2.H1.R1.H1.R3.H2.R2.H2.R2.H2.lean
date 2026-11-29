import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k h
  have := Finset.card_nsmul_le_sum I f k h
  simpa [smul_eq_mul, mul_comm] using this
