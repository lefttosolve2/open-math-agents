import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H2 := by
  intro n p hp hn j hj
  have hp1 : 1 < p := by
    have := Nat.Prime.two_le hp
    omega
  have hlt : 2 * n < p ^ j := Nat.lt_pow_of_log_lt hp1 hj
  exact Nat.div_eq_of_lt hlt
