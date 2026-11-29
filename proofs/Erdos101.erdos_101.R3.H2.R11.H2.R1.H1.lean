import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R1
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (declaration discard_bound), so the step is closed by it.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1.discard_bound
