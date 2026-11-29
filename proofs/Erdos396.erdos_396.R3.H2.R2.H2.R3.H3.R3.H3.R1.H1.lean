import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R1.H1

Upper bound on Kummer carry index `j ≤ Nat.log p (2 * n)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R1.H1 := by
  intro p n j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
