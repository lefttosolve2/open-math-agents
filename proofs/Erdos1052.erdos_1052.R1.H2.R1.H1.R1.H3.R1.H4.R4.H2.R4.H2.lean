import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R4

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.H2.R4.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.H2.R4
-- The reduction file already proves this hypothesis as `small_support_bound`.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R4.H2 := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R4.small_support_bound
