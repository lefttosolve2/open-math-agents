import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2.H1 := by
  intro p n j hp hj hle
  have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
  have hpow : p ^ j ≤ 2 * n := hle.trans (Nat.mul_le_mul_left 2 hmod)
  exact Nat.le_log_of_pow_le (by have h := hp.two_le; omega) hpow
