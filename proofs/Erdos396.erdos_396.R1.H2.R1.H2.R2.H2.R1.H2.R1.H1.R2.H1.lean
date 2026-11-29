import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @weed1231
-- x = p * (x / p), so p ^ 2 = p * p ≤ p * (2 * (x / p)) = 2 * x.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hd hc
  have hx : p * (x / p) = x := Nat.mul_div_cancel' hd
  calc p ^ 2 = p * p := pow_two p
    _ ≤ p * (2 * (x / p)) := Nat.mul_le_mul_left p hc
    _ = 2 * (p * (x / p)) := by ring
    _ = 2 * x := by rw [hx]
