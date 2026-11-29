import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R2.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2.H1 := by
  intro n p i hi hin hd
  obtain ⟨c, hc⟩ := hd
  have h : n = i + p * c := by omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

