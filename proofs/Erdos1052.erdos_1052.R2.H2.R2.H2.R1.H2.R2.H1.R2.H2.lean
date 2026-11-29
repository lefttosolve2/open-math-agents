import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R2.H2 := by
  intro p e hp hp2 hp4 hodd
  obtain ⟨k, hk⟩ := hodd
  have hdvd : 4 ∣ 1 + p ^ e := by
    have h2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
    have h1 : p ^ (2 * k) % 4 = 1 := by rw [pow_mul, Nat.pow_mod, h2, one_pow]; norm_num
    rw [hk, Nat.dvd_iff_mod_eq_zero, pow_succ, Nat.add_mod, Nat.mul_mod, h1, hp4]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using hdvd)
