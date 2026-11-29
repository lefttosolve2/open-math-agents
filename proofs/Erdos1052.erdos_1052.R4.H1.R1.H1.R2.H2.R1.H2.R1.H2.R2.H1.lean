import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro n q hn ha hq hne
  apply OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.shift_capacity hn ha hq hne
  intro p hp
  exact Finset.mem_filter.mp hp
