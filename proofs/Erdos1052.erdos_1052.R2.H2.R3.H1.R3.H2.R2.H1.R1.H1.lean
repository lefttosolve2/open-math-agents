import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

private lemma sub_one_dvd_pow_sub_one (x k : ℕ) (hx : 1 ≤ x) : x - 1 ∣ x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨x ^ n + t, ?_⟩
    have hxn : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
    have h1 : (x - 1) * x ^ n + (x ^ n - 1) = x ^ (n + 1) - 1 := by
      zify [hx, hxn, Nat.one_le_pow (n + 1) x (by omega)]
      ring
    rw [mul_add, ← ht, h1]

private lemma four_pow_mod_three (k : ℕ) : (2 ^ 2) ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

private lemma mersenne_props {q : ℕ} (hqp : q.Prime) (hq3 : 3 < q) (hmer : ordCompl[2] (1 + q) = 1) :
    1 + q = 2 ^ ((1 + q).factorization 2) ∧ 3 ≤ (1 + q).factorization 2 ∧
      Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7 := by
  set e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at h
    exact h
  have he3 : 3 ≤ e := by
    by_contra hlt
    have hle : e ≤ 2 := by omega
    have hpow : 2 ^ e ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
    omega
  have heP : Nat.Prime e := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hme => ?_⟩
    obtain ⟨k, hk⟩ := hme
    have hpow_dvd : 2 ^ m - 1 ∣ 2 ^ e - 1 := by
      rw [hk, pow_mul]
      exact sub_one_dvd_pow_sub_one (2 ^ m) k (Nat.one_le_pow m 2 (by decide))
    have hqeq : q = 2 ^ e - 1 := by omega
    rw [← hqeq] at hpow_dvd
    have h2m_gt : 1 < 2 ^ m - 1 := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      omega
    have h2m_lt : 2 ^ m - 1 < q := by
      have : 2 ^ m < 2 ^ e := Nat.pow_lt_pow_right (by decide) hmlt
      omega
    rcases hqp.eq_one_or_self_of_dvd (2 ^ m - 1) hpow_dvd with h1 | hself <;> omega
  have h8 : 8 ∣ 1 + q := by
    rw [← h2e]
    exact (by decide : 8 = 2 ^ 3) ▸ pow_dvd_pow 2 he3
  have hq7 : 7 ≤ q := by have := Nat.le_of_dvd (by omega) h8; omega
  have hodd_e : Odd e := heP.odd_of_ne_two (by omega)
  have h2e_mod3 : 2 ^ e % 3 = 2 := by
    obtain ⟨k, hk⟩ := hodd_e
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, four_pow_mod_three k]
  have hq24 : q % 24 = 7 := by
    have h1q3 : (1 + q) % 3 = 2 := by rw [← h2e]; exact h2e_mod3
    omega
  exact ⟨h2e.symm, he3, heP, hq7, hq24⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H1 := by
  intro q hqp hq3 hmer
  obtain ⟨_, he3, heP, _, _⟩ := mersenne_props hqp hq3 hmer
  exact ⟨he3, heP⟩
