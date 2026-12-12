import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro p e _ _ h4 he
  have h1 : p + 1 ∣ p ^ e + 1 ^ e := Odd.nat_add_dvd_pow_add_pow p 1 he
  have h2 : (2 : ℕ) ^ 2 ∣ 1 + p ^ e := by
    have : (4 : ℕ) ∣ p + 1 := by omega
    have h3 := this.trans h1
    rw [one_pow, add_comm] at h3
    simpa using h3
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).1 h2
