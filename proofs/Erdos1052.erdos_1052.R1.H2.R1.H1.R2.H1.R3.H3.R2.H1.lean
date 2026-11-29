import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R2
-- Credit: @MrSeizy
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro p e hp hp2 h
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hmod4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · have h2 : (p * p) % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h1 <;> (rw [Nat.mul_mod, h1]; try norm_num)
      rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, h2, one_pow]; try norm_num
    · rw [Nat.pow_mod, h1, one_pow]; try norm_num
  have h2dvd : 2 ∣ 1 + p ^ e := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + p ^ e) := by omega
  have hlo : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  omega
