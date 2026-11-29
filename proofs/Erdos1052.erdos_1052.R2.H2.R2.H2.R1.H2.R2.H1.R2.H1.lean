import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R2
-- Credit: @ChristFollower873461
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R2.H1 := by
  intro p e hp hp2 h
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have hpe : p ^ e % 4 = 1 := by
    rcases h with ⟨k, hk⟩ | hp4
    · have hp2_mod : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4 <;> rw [h4]
      rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod, hp2_mod, one_pow]; rfl
    · rw [Nat.pow_mod, hp4, one_pow]; rfl
  have hd1 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one]
    omega
  have hnd2 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    change ¬ 4 ∣ 1 + p ^ e
    omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd1
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2)
  omega
