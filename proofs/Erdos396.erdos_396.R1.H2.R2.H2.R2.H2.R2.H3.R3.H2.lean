import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H2 := by
  intro n p hp hn j hj
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hj)
