import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3.H2 := by
  intro p e
  simpa [Nat.add_comm] using (Nat.coprime_add_self_left (n := p ^ e) (m := 1))
