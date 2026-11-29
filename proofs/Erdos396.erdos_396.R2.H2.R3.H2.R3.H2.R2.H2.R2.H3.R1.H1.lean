import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1
import Mathlib

-- A base-p digit at least p / 2 forces a carry one place higher.
-- Credit: @25wrt2wrbr-max

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1.H1 := by
  intro p n _ ⟨r, hr⟩
  refine ⟨r + 1, Nat.succ_le_succ (Nat.zero_le r), ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc
    p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
