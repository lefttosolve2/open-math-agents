import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R2.H3.R1
-- Credit: @diesimones
-- H1 := ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →     ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1.H1 := by
  rintro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have h1 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [Nat.zero_le (n % p ^ r)]

