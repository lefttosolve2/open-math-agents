import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R1.H1
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
