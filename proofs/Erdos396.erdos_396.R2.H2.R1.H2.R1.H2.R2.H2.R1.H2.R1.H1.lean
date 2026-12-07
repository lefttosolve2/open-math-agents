import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3.H1 (identical hypothesis statement).
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  rintro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [h1, Nat.zero_le (n % p ^ r)]
