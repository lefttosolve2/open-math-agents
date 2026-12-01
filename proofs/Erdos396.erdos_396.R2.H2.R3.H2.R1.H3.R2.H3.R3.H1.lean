import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2_H3_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R2.H3.R3.H1` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2_H3_R3.H1 := by
  intro p n r _ hr1 hdig
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  refine ⟨r + 1, by omega, ?_⟩
  calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
    _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
    _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
    _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
    _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
