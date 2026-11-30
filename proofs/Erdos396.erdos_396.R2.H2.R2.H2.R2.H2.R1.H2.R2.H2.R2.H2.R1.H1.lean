import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m r h
  calc
    p ^ (r + 1) = p ^ r * p := by rw [Nat.pow_succ]
    _ = p * p ^ r := by rw [Nat.mul_comm]
    _ ≤ (2 * ((m / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right _ h
    _ = 2 * (((m / p ^ r) % p) * p ^ r) := by rw [Nat.mul_assoc]
    _ = 2 * (p ^ r * ((m / p ^ r) % p)) := by rw [Nat.mul_comm ((m / p ^ r) % p)]
    _ ≤ 2 * (m % p ^ r + p ^ r * ((m / p ^ r) % p)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = 2 * (m % p ^ (r + 1)) := by rw [← Nat.mod_pow_succ]
