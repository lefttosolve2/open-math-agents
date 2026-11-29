import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R1.H1 := by
  intro p n j hp hj hle
  have hpow : p ^ j ≤ 2 * n := by
    have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
    exact le_trans hle (Nat.mul_le_mul_left 2 hmod)
  exact Nat.le_log_of_pow_le hp.one_lt hpow
