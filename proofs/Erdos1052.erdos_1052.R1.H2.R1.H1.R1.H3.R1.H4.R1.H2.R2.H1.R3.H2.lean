import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R3.H2:
-- if 2 ^ v ≤ n ≤ B then v ≤ log2 B.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H2 :=
  fun _ _ _ h hB => Nat.le_log_of_pow_le (by norm_num) (h.trans hB)
