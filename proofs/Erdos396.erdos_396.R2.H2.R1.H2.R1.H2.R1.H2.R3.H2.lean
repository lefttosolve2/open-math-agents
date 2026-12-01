import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro n p hp hn j hj
  have hlt : 2 * n < p ^ j := Nat.lt_pow_of_log_lt hp.one_lt hj
  exact Nat.div_eq_of_lt hlt
