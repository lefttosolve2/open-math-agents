import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2
-- Credit: @ChristFollower873461
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H2 := by
  intro p e _ _ hp4 ⟨k, hk⟩
  have hp2 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
  have hpe : p ^ e % 4 = 3 := by
    rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hp2, one_pow, hp4]; rfl
  have hdvd : 2 ^ 2 ∣ 1 + p ^ e := by
    change 4 ∣ 1 + p ^ e
    omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd
