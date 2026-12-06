import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hq]
  have h := Nat.div_mul_le_self n (p ^ j)
  calc 2 * (n / p ^ j) * p ^ j = 2 * ((n / p ^ j) * p ^ j) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 h

-- retrigger check post-merge

-- retrigger check 2026-12-06
