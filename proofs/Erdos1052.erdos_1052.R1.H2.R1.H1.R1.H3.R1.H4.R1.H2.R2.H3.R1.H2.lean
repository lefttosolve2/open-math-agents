import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R1

-- Credit: @eltociear
-- 2 ^ v ≤ B gives v ≤ log₂ B (Nat.le_log_of_pow_le).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R1.H2 := fun _ _ _ h => Nat.le_log_of_pow_le (by norm_num) h
