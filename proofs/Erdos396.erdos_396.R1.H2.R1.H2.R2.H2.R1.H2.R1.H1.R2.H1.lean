import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @whiteblueman
-- Divisibility bound: if p divides x and p <= 2 * (x / p), then p ^ 2 <= 2 * x.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hdv hle
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact Nat.zero_le _
  · obtain ⟨k, hk⟩ := hdv
    have hxp : x / p = k := Nat.div_eq_of_eq_mul_left hp0 (hk.trans (Nat.mul_comm p k))
    have hle' : p ≤ 2 * k := by rwa [hxp] at hle
    rw [hk]
    calc p ^ 2 = p * p := Nat.pow_two p
      _ ≤ p * (2 * k) := Nat.mul_le_mul (Nat.le_refl p) hle'
      _ = 2 * (p * k) := by ring
