import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H3.R3.H1 (identical hypothesis statement).
-- Shorter proof: ported from the twin step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R1.H1 (identical hypothesis statement).

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R1
-- Nat.factorization_def.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H2 := fun _ m h => (Nat.factorization_def m h).symm
