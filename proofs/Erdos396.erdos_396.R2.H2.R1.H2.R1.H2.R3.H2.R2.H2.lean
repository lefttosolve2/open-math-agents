import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro n p j _ _ h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
