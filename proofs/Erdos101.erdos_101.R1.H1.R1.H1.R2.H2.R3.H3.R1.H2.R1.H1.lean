import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3.R1.H2.R1
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (declaration extracted_matching), so the step is closed by it.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1.extracted_matching
