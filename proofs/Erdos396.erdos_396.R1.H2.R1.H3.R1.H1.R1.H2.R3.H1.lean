import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H1 := by
  intro p m r hp _ hle
  have hp1 : 1 < p := by
    have := Nat.Prime.two_le hp
    omega
  have hmod : m % p ^ r ≤ m := by
    have h := Nat.le_add_right (m % p ^ r) (p ^ r * (m / p ^ r))
    rwa [Nat.mod_add_div] at h
  have hpow : p ^ r ≤ 2 * m := le_trans hle (Nat.mul_le_mul_left 2 hmod)
  exact Nat.le_log_of_pow_le hp1 hpow
