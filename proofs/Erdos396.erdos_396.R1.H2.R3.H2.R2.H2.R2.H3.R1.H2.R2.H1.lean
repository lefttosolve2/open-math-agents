import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R1.H2.R2.H1
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2.H1 := by
  intro p n j hp hj hle
  have h1 : p ^ j ≤ 2 * n := le_trans hle (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact Nat.le_log_of_pow_le hp.one_lt h1
