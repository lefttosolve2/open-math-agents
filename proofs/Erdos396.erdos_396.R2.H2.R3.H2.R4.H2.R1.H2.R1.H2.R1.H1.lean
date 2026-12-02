import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hip hin hd
  obtain ⟨k, hk⟩ := hd
  have h : n = i + p * k := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
