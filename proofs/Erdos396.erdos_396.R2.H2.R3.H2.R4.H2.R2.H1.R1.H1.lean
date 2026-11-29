import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1
import Mathlib

/-! A divisor below the modulus is the residue. -/

open Nat

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1.H1 := by
  intro n p i hip hin hdiv
  obtain ⟨k, hk⟩ := exists_eq_mul_right_of_dvd hdiv
  have hn : n = i + p * k := by
    rw [← Nat.add_sub_of_le hin, hk]
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
