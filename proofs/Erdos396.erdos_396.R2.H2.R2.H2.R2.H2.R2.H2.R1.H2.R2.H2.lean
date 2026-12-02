import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro p c r hp h
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (c / p ^ r % p)) := Nat.mul_le_mul_left _ h
  have h2 : p ^ r * (2 * (c / p ^ r % p)) = 2 * (p ^ r * (c / p ^ r % p)) := by ring
  linarith [Nat.zero_le (c % p ^ r)]
