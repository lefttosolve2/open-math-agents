import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H4.R1.H1

Divisibility of `t * (k + 1)! ^ (k + 1)` by `p ^ (k + 1)` for prime `p ≤ k + 1`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R1.H1 := by
  intro k t p hp hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) _) t
