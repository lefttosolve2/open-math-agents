import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2.H1 := by
  intro q r hr_prime h32 hv4 hr3 hr5
  have h1q_ne0 : 1 + q ≠ 0 := by omega
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mp (by simpa using h32)
  have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
  have h128 : 128 ∣ 1 + q := by
    have hpow : 2 ^ 7 ∣ 1 + q :=
      (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mpr hv7
    simpa using hpow
  have hr13 : 13 ≤ r := by
    by_contra hlt
    have hle : r ≤ 12 := by omega
    have hge2 : 2 ≤ r := hr_prime.two_le
    interval_cases r <;> omega
  have hpow_ge : 128 ≤ 2 ^ (1 + q).factorization 2 := by
    calc
      128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hv7
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hq1663 : 1663 ≤ q := by
    have h128r : 128 * r ≤ 1 + q := by
      calc
        128 * r ≤ 2 ^ (1 + q).factorization 2 * r := Nat.mul_le_mul_right r hpow_ge
        _ = 1 + q := hfac
    omega
  exact ⟨hv7, h128, hr13, hq1663⟩
