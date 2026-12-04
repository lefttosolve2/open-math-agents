import OMAReductions.R_oeis_a059917_R1

open OMA.S_oeis_a059917

private def sqMod (p b : ℕ) : ℕ → ℕ
  | 0 => b % p
  | k + 1 => (sqMod p b k) ^ 2 % p

private lemma sqMod_spec (p b k : ℕ) :
    ((sqMod p b k : ℕ) : ZMod p) = (b : ZMod p) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp [sqMod]
  | succ k ih =>
    change (((sqMod p b k) ^ 2 % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private lemma not_prime_a_of_factor {n p : ℕ} (hp1 : 1 < p) (hp_odd : p % 2 = 1)
    (hsq : sqMod p 3 n = p - 1) (hbound : 2 * p < 3 ^ (2 ^ n)) :
    ¬ (a n).Prime := by
  have hdvd_num : p ∣ 3 ^ (2 ^ n) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← sqMod_spec, hsq]
    have h1 : 1 ≤ p := by omega
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
  have heven : 2 ∣ 3 ^ (2 ^ n) + 1 := by
    have hodd : Odd (3 ^ (2 ^ n)) := Odd.pow (by decide)
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hp_odd
  have h2p : 2 * p ∣ 3 ^ (2 ^ n) + 1 := hcop.mul_dvd_of_dvd_of_dvd heven hdvd_num
  obtain ⟨q, hq⟩ := h2p
  have ha_eq : a n = p * q := by
    unfold a
    rw [hq, show 2 * p * q = 2 * (p * q) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  have hdvd_a : p ∣ a n := ⟨q, ha_eq⟩
  have hlt : p < a n := by
    unfold a
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd_a hp1 hlt

private lemma pow_three_ge {n : ℕ} (hn : 7 ≤ n) : 3 ^ 20 ≤ 3 ^ (2 ^ n) := by
  apply Nat.pow_le_pow_right (by norm_num)
  have : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n hlo hhi
  have hge7 : 7 ≤ n := by omega
  have hbig : 3 ^ 20 ≤ 3 ^ (2 ^ n) := pow_three_ge hge7
  interval_cases n
  · exact not_prime_a_of_factor (p := 257) (by norm_num) (by decide) (by decide) (by omega)
  · exact not_prime_a_of_factor (p := 12289) (by norm_num) (by decide) (by decide) (by omega)
  · exact not_prime_a_of_factor (p := 134382593) (by norm_num) (by decide) (by decide) (by omega)
  · exact not_prime_a_of_factor (p := 59393) (by norm_num) (by decide) (by decide) (by omega)
  · exact not_prime_a_of_factor (p := 790529) (by norm_num) (by decide) (by decide) (by omega)
