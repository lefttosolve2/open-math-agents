import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2
-- Credit: @heftystepon123-bit
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1 := by
  intro p e
  have hpow : ∀ k : ℕ, p % 3 = 2 → p ^ (2 * k) % 3 = 1 := by
    intro k hp
    rw [Nat.pow_mod, hp, pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl, Nat.pow_mod]
    simp
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_succ, Nat.mul_mod, hpow k hp, hp]
  · intro h hdvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hdvd
    rcases h with hp | ⟨hp, ⟨k, rfl⟩⟩
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow]
        rfl
      rw [h1] at hdvd
      omega
    · rw [show k + k = 2 * k by omega, hpow k hp] at hdvd
      omega
