import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R1.H2`
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj2 hrem
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  constructor
  · calc p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
      _ ≤ 2 * (n % p ^ j) := hrem
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))
  · have h2n : p ^ j * (2 * (n / p ^ j) + 1) ≤ 2 * n := by
      have hdiv := Nat.div_add_mod n (p ^ j)
      have hmul : p ^ j * (2 * (n / p ^ j) + 1) = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
      omega
    have hdiv_ge : 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j :=
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact h2n)
    omega
