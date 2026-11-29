import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @whiteblueman
-- For 0 < p dividing x: p <= 2 * (x / p) is equivalent to p ^ 2 <= 2 * x.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp0 hdv
  obtain ⟨k, hk⟩ := hdv
  have hxp : x / p = k := Nat.div_eq_of_eq_mul_left hp0 (hk.trans (Nat.mul_comm p k))
  constructor
  · intro hle
    have hle' : p ≤ 2 * k := by rwa [hxp] at hle
    rw [hk]
    calc p ^ 2 = p * p := Nat.pow_two p
      _ ≤ p * (2 * k) := Nat.mul_le_mul (Nat.le_refl p) hle'
      _ = 2 * (p * k) := by ring
  · intro h2
    rw [hxp]
    rw [hk] at h2
    have h22 : 2 * (p * k) = p * (2 * k) := by ring
    rw [Nat.pow_two p, h22] at h2
    exact Nat.le_of_mul_le_mul_left h2 hp0
