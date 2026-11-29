import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3

private lemma two_pow_mod_three_even (k : ℕ) : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
    rw [h, Nat.mul_mod, ih]

private lemma two_pow_mod_three_odd (k : ℕ) : (2 ^ (2 * k + 1)) % 3 = 2 := by
  have h : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
  rw [h, Nat.mul_mod, two_pow_mod_three_even k]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H1 := by
  intro q r hq hr h32 heq
  have h1q_ne0 : 1 + q ≠ 0 := by omega
  have h5 : 5 ≤ (1 + q).factorization 2 := by
    have hpow : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mp hpow
  have hpow_ge : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) h5
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q := by
    rw [← heq]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hq95 : 95 ≤ q := by
    have h32r : 32 * r ≤ 1 + q := by
      calc
        32 * r ≤ 2 ^ (1 + q).factorization 2 * r := Nat.mul_le_mul_right r hpow_ge
        _ = 1 + q := hfac
    omega
  have hq3 : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h1 | h3
    · omega
    · omega
  have hq5 : q % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h1 | h5'
    · omega
    · omega
  refine ⟨hq95, hq3, hq5, ?_⟩
  intro hr3
  set v : ℕ := (1 + q).factorization 2
  rcases Nat.even_or_odd v with ⟨k, hk⟩ | hodd
  · have hv2k : v = 2 * k := by omega
    have hmod1 : (1 + q) % 3 = 1 := by
      rw [← hfac, hv2k, Nat.mul_mod, two_pow_mod_three_even k, hr3]
    omega
  · refine ⟨hodd, ?_⟩
    rcases hodd with ⟨k, hk⟩
    have hmod2 : (1 + q) % 3 = 2 := by
      rw [← hfac, hk, Nat.mul_mod, two_pow_mod_three_odd k, hr3]
    omega
