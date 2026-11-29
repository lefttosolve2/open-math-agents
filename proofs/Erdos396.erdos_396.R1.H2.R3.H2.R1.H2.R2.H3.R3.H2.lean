import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R3.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3.H2 := by
  intro n p hp hn j hj
  apply Nat.div_eq_of_lt
  exact (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mp hj

