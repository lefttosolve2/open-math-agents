import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i hin hdvd hcof
  have hmul : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hdvd
  have hsq : p ^ 2 ≤ 2 * (n - i) := by
    calc p ^ 2 = p * p := pow_two p
      _ ≤ p * (2 * ((n - i) / p)) := Nat.mul_le_mul_left p hcof
      _ = 2 * (p * ((n - i) / p)) := by ring
      _ = 2 * (n - i) := by rw [hmul]
  omega
