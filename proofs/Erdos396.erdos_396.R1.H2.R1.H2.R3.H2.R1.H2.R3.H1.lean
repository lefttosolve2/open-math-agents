import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R3.H1
-- Credit: @dogaozden

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro p n j hp h
  exact Nat.le_log_of_pow_le hp (h.trans (by have := Nat.mod_le n (p ^ j); omega))
