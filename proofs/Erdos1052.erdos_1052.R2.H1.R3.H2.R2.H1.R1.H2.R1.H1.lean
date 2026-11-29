import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
