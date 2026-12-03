import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3
-- Credit: @shtorin
-- H1 := ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H1 := by
  intro n p r _ hd
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
