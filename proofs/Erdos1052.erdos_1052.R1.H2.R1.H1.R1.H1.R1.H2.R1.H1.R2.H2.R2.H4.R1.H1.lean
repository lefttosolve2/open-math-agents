import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R2.H4.R1.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R2.H4.R1
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (theorem proved_H1, from
-- ReserveChain.original_large_prime_budget), so the step is closed by that theorem.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H4_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2_H4_R1.proved_H1
