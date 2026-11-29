import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3

-- Problem: Erdos1052.erdos_1052.R3.H2.R3.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H2 := by
  intro p e hp hp2 hcase
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hpe_mod4 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | hp4
    · have hp2_mod4 : p ^ 2 % 4 = 1 := by
        have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h with h1 | h3
        · rw [sq, Nat.mul_mod, h1]
        · rw [sq, Nat.mul_mod, h3]
      have hpow : p ^ (k + k) = (p ^ 2) ^ k := by
        rw [← two_mul, pow_mul]
      rw [hpow, Nat.pow_mod, hp2_mod4, one_pow]
      rfl
    · rw [Nat.pow_mod, hp4, one_pow]
      rfl
  have hm_mod4 : (1 + p ^ e) % 4 = 2 := by omega
  have hm0 : 1 + p ^ e ≠ 0 := by omega
  have hdvd1 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have hndvd2 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
    omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp hdvd1
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h2
    exact hndvd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mpr h2)
  omega
