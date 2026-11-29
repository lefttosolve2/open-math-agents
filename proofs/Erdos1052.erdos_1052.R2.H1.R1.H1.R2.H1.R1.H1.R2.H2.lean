import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R2
-- Credit: @MrSeizy
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2.H2 := by
  intro p e hp hp2 hp4 hodd
  obtain ⟨k, rfl⟩ := hodd
  have hpow4 : p ^ (2 * k + 1) % 4 = 3 := by
    have hsq : (p * p) % 4 = 1 := by rw [Nat.mul_mod, hp4]; try norm_num
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]
    try norm_num
  have h4dvd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
