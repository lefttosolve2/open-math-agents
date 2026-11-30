import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hsq : p ^ 2 % 4 = 1 := by
    have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h with h | h
    · rw [Nat.pow_mod, h]
    · rw [Nat.pow_mod, h]
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; norm_num
    · rw [Nat.pow_mod, h1, one_pow]; norm_num
  have hm : 1 + p ^ e = 2 * (2 * (p ^ e / 4) + 1) := by omega
  rw [hm, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]
