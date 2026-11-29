import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3

private lemma two_pow_mod31 (v : ℕ) : (2 ^ v) % 31 = (2 ^ (v % 5)) % 31 := by
  have hdiv : v = 5 * (v / 5) + v % 5 := (Nat.div_add_mod v 5).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have h32 : (2 ^ 5) ^ (v / 5) % 31 = 1 := by
    induction (v / 5) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
  rw [Nat.mul_mod, h32, one_mul, Nat.mod_mod]

private lemma single_step_bound {x : ℕ} (h32 : 32 ∣ 1 + x) :
    32 * ordCompl[2] (1 + x) ≤ 1 + x := by
  have hx_ne0 : 1 + x ≠ 0 := by omega
  have hv5 : 5 ≤ (1 + x).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx_ne0).mp (by simpa using h32)
  have hpow_ge : 32 ≤ 2 ^ (1 + x).factorization 2 := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + x).factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hv5
  calc
    32 * ordCompl[2] (1 + x) ≤ 2 ^ (1 + x).factorization 2 * ordCompl[2] (1 + x) :=
      Nat.mul_le_mul_right _ hpow_ge
    _ = 1 + x := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3.H1 := by
  intro q hq d hdd3 h32q h32d hnd5
  set r : ℕ := ordCompl[2] (1 + q)
  set s : ℕ := ordCompl[2] (1 + r)
  have hr_step : 32 * s ≤ 1 + r := single_step_bound h32d
  have hq_step : 32 * r ≤ 1 + q := single_step_bound h32q
  have hq_big : 2883 ≤ q := by nlinarith
  have hv_mod_ne0 : (1 + q).factorization 2 % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
  have hv_lt5 : (1 + q).factorization 2 % 5 < 5 := Nat.mod_lt _ (by decide)
  refine ⟨by omega, by omega, ?_⟩
  intro hbad
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h1q_mod31 : (1 + q) % 31 = 1 := by
    rw [← hfac, Nat.mul_mod, two_pow_mod31, ← Nat.mul_mod]
    exact hbad
  have hq31 : 31 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hq).mp hq31 with h1 | h31 <;> omega
