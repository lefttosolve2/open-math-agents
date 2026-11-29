import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R3.H3
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n p j hp hn hle
  have hp1 : 1 < p := by
    have := Nat.Prime.two_le hp
    omega
  have hmod : n % p ^ j ≤ n := by
    have h := Nat.le_add_right (n % p ^ j) (p ^ j * (n / p ^ j))
    rwa [Nat.mod_add_div] at h
  have hpow : p ^ j ≤ 2 * n := le_trans hle (Nat.mul_le_mul_left 2 hmod)
  exact Nat.le_log_of_pow_le hp1 hpow
