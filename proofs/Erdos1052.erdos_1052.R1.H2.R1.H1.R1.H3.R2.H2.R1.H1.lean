import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @tsik2011-dev

private theorem two_adic_shift_one {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    1 ≤ (1 + p).factorization 2 := by
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)]
  omega

private theorem two_adic_shift_mod4_three {p : ℕ} (hp3 : 3 ≤ p) (h3 : p % 4 = 3) :
    2 ≤ (1 + p).factorization 2 := by
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)]
  omega

private theorem two_adic_shift_mod4_one {p : ℕ} (hp3 : 3 ≤ p) (h1 : p % 4 = 1) :
    (1 + p).factorization 2 = 1 := by
  have hge : 1 ≤ (1 + p).factorization 2 := two_adic_shift_one hp3 (by omega)
  have hlt : ¬ 2 ≤ (1 + p).factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)]
    omega
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp hp3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  exact ⟨two_adic_shift_one hp3 hodd, two_adic_shift_mod4_three hp3, two_adic_shift_mod4_one hp3⟩
