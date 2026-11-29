import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H2 := by
  intro n p j hp _ hle
  exact le_trans hle (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))

