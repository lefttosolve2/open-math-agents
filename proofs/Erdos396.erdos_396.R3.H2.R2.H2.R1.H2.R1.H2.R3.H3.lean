import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R3

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R3.H3 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R3.H3 :=
  fun n p j hp _ h => Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
