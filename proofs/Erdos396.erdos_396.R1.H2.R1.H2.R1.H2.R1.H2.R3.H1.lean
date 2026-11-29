import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R3.H1`

If `p ≤ 2 * ((n / p ^ r) % p)` with `1 ≤ r`, then `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`
(hence `p ^ (r + 1) ≤ n + n` and `r + 1 ≤ Nat.log p (n + n)`), giving a carry at
`a = r + 1 ∈ Ico 2 (Nat.log p (n + n) + 1)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro p n r hp hr hdig
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
      _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
      _ = n % p ^ (r + 1) + n % p ^ (r + 1) := by rw [pow_succ, two_mul]
  have hle : p ^ (r + 1) ≤ n + n := by
    have := Nat.mod_le n (p ^ (r + 1))
    omega
  have hlog : r + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  exact ⟨r + 1, mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hlog⟩, hcarry⟩

