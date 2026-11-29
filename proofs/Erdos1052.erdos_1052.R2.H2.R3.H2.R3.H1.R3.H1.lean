import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H1 := by
  intro q hr h32
  dsimp only
  set r : ℕ := ordCompl[2] (1 + q)
  have h1q_ne0 : 1 + q ≠ 0 := by omega
  have hv5 : 5 ≤ (1 + q).factorization 2 := by
    have hpow : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization h1q_ne0).mp hpow
  have hpow_ge : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hv5
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h32r : 32 * r ≤ 1 + q := by
    calc
      32 * r ≤ 2 ^ (1 + q).factorization 2 * r := Nat.mul_le_mul_right r hpow_ge
      _ = 1 + q := hfac
  have h31r : 31 * r ≤ q := by omega
  have hndvd2 : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two h1q_ne0
  have hodd : Odd r := Nat.odd_iff.mpr (by omega)
  exact ⟨hv5, hodd, h32r, h31r⟩
