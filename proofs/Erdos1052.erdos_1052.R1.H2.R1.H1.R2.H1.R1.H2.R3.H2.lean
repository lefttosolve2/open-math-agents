import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3
-- Credit: @whiteblueman
-- The factor p ^ e is coprime to 1 + p ^ e: adding p ^ e to 1 preserves coprimality.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H2 := by
  intro p e
  exact (Nat.coprime_add_self_left (m := 1) (n := p ^ e)).mpr (Nat.coprime_one_left (p ^ e))
