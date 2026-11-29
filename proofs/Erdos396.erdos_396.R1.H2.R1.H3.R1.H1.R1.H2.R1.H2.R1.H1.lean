import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- If p divides X then X % p = 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro X p h hd
  rw [Nat.mod_eq_zero_of_dvd hd] at h
  exact Nat.lt_irrefl 0 h
