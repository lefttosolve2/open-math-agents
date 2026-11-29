import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3

-- Shorter proof. Credit: @mhismail3, porting the merged proof of the identical statement
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
