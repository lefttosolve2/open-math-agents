import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R1
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (theorem small_prime_sieve), so the step
-- is closed by that theorem.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1.small_prime_sieve
