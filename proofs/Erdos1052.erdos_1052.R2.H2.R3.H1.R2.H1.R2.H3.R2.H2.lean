import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R2
theorem four_dvd (p e : ℕ) (hp4 : p % 4 = 3) (he : Odd e) : 4 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h9 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
  have hk : (p ^ 2) ^ k % 4 = 1 := by
    rw [Nat.pow_mod, h9, one_pow]
    norm_num
  have : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, hk, hp4]
  omega
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R2.H2 := by
  intro p e _ _ hp4 he
  have h4 := four_dvd p e hp4 he
  have h4' : 2 ^ 2 ∣ 1 + p ^ e := by simpa using h4
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4'
