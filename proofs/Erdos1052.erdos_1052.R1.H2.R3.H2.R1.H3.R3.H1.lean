import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H1 := by
  intro p e
  rw [add_comm]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
