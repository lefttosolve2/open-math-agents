import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H4.R1.H1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1.H1 := by
  intro k t p hp hple
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hple) (k + 1)) t
