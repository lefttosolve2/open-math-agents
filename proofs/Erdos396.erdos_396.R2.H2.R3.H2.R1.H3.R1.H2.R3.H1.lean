import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R3.H1`

From `p ≤ 2 * ((q / p ^ r) % p)`, base-`p` extraction yields `p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1))`.
Multiplying by `p` and adding `2 * i ≥ 0` gives `p ^ (r + 2) ≤ 2 * (p * (q % p ^ (r + 1)) + i)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3.H1 := by
  intro p q i r hp hdig
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
      _ ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
      _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
      _ = 2 * (q % p ^ (r + 1)) := by rw [pow_succ]
  calc p ^ (r + 2) = p * p ^ (r + 1) := by rw [pow_succ']
    _ ≤ p * (2 * (q % p ^ (r + 1))) := Nat.mul_le_mul_left p hcarry
    _ = 2 * (p * (q % p ^ (r + 1))) := by ring
    _ ≤ 2 * (p * (q % p ^ (r + 1)) + i) := by omega

