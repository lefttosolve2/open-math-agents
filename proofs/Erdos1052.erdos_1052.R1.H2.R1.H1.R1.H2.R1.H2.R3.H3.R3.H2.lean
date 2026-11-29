import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R3
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (declaration nonprime_factorization_zero), so the step is closed by it.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3.H2 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3.nonprime_factorization_zero
