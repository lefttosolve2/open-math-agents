import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro t p _hdiv hle
  calc
    p ^ 2 = p * p := by rw [Nat.pow_two]
    _ ≤ (2 * (t / p)) * p := Nat.mul_le_mul_right _ hle
    _ = 2 * ((t / p) * p) := by rw [Nat.mul_assoc]
    _ ≤ 2 * t := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
