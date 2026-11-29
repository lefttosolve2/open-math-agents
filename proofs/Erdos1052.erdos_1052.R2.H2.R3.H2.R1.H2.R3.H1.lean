import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3

private lemma two_pow_mod7 (v : ℕ) : (2 ^ v) % 7 = (2 ^ (v % 3)) % 7 := by
  have hdiv : v = 3 * (v / 3) + v % 3 := (Nat.div_add_mod v 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have h8 : (2 ^ 3) ^ (v / 3) % 7 = 1 := by
    induction (v / 3) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
  rw [Nat.mul_mod, h8, one_mul, Nat.mod_mod]

private lemma two_pow_mod17 (v : ℕ) : (2 ^ v) % 17 = (2 ^ (v % 8)) % 17 := by
  have hdiv : v = 8 * (v / 8) + v % 8 := (Nat.div_add_mod v 8).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have h256 : (2 ^ 8) ^ (v / 8) % 17 = 1 := by
    induction (v / 8) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
  rw [Nat.mul_mod, h256, one_mul, Nat.mod_mod]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3.H1 := by
  intro q hq r hr_prime h32 hv4 hr3 hr5
  have h1q_ne0 : 1 + q ≠ 0 := by omega
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mp (by simpa using h32)
  have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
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
  constructor
  · intro hbad
    have h1q_mod7 : (1 + q) % 7 = 1 := by
      rw [← hfac, Nat.mul_mod, two_pow_mod7, ← Nat.mul_mod]
      exact hbad
    have hq7 : 7 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hq).mp hq7 with h1 | h7 <;> omega
  · intro hbad
    have h1q_mod17 : (1 + q) % 17 = 1 := by
      rw [← hfac, Nat.mul_mod, two_pow_mod17, ← Nat.mul_mod]
      exact hbad
    have hq17 : 17 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hq).mp hq17 with h1 | h17 <;> omega
