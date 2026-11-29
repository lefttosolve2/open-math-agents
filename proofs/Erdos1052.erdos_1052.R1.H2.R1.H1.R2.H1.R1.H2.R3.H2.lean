import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H2 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
