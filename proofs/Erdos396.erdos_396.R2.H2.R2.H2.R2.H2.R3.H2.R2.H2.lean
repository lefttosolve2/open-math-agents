import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2.H2 (identical hypothesis statement).
-- Credit: 

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2.H2 := fun n p j _ _ h => by have := Nat.mod_le n (p ^ j); omega
