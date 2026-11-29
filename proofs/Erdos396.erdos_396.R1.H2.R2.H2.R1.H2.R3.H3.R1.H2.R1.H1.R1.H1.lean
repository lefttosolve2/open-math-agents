import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H1.R1
-- Credit: @whiteblueman
-- Residue fact: if i < p, i <= n and p divides n - i, then n % p = i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro n p i hi hle hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = i + k * p := by
    rw [← Nat.add_sub_cancel' hle, hk, Nat.mul_comm]
  rw [hn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
