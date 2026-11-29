import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3
-- Credit: @ChristFollower873461
-- H1 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, k, hk⟩
    have hp2 : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hp]
    have hpe : p ^ e % 3 = 2 := by
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hp2, one_pow, hp]; rfl
    omega
  · rintro (hp1 | ⟨hp2_mod, k, hk⟩)
    · have hpe : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp1, one_pow]; rfl
      omega
    · have hp2 : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod, hp2_mod]
      have hpe : p ^ e % 3 = 1 := by
        rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod, hp2, one_pow]; rfl
      omega
