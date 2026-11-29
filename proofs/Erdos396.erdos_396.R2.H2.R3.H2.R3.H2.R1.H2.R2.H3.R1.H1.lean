import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1.H1 := by
  rintro p n _hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  have hdiv : n % p ^ (r + 1) = p ^ r * ((n / p ^ r) % p) + n % p ^ r := by
    have h1 : n % (p ^ r * p) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := Nat.mod_mul
    rw [pow_succ, h1, add_comm]
  have hmul : p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hr
  have h2 : p ^ r * (2 * ((n / p ^ r) % p)) = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
  calc p ^ (r + 1)
      = p ^ r * p := pow_succ p r
    _ ≤ 2 * (p ^ r * ((n / p ^ r) % p)) := h2 ▸ hmul
    _ ≤ 2 * (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
    _ = 2 * (n % p ^ (r + 1)) := by rw [hdiv]
