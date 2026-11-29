import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro n p j hp
  have hP : 0 < p ^ j := pow_pos hp j
  have he : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    have := Nat.div_add_mod n (p ^ j)
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [this]
      _ = _ := by ring
  rw [he, Nat.mul_add_div hP]
  have hiff : 1 ≤ 2 * (n % p ^ j) / p ^ j ↔ p ^ j ≤ 2 * (n % p ^ j) := by
    rw [Nat.le_div_iff_mul_le hP, one_mul]
  omega
