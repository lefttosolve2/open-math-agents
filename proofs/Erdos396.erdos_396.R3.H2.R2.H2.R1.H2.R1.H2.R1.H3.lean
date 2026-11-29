import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R1.H3`

Write `n = p ^ j * (n / p ^ j) + n % p ^ j`. Then
`2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j)`, and
`1 ≤ 2 * (n % p ^ j) / p ^ j` holds exactly when `p ^ j ≤ 2 * (n % p ^ j)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j)
    rw [mul_left_comm, ← mul_add, this]
  have h2 : (2 * n) / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hq]
  rw [h2]
  constructor
  · intro h
    have : 1 ≤ 2 * (n % p ^ j) / p ^ j := (Nat.le_div_iff_mul_le hq).2 (by simpa using h)
    omega
  · intro h
    have h' : 1 ≤ 2 * (n % p ^ j) / p ^ j := by omega
    simpa using (Nat.le_div_iff_mul_le hq).1 h'
