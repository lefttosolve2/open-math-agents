import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hmod : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h4 with h4 | h4 <;> simp [Nat.pow_mod, h4]
      rw [this]; simp
    · rw [Nat.pow_mod, h1]; simp
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have h2 : (2 : ℕ) ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one]; omega
  have h4 : ¬ (2 : ℕ) ^ 2 ∣ 1 + p ^ e := by
    intro hd
    have : (4 : ℕ) ∣ 1 + p ^ e := by simpa using hd
    omega
  have a1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).1 h2
  have a2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle =>
    h4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).2 hle)
  omega
