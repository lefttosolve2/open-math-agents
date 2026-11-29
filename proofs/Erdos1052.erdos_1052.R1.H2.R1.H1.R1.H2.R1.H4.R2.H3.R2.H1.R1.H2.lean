import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1

-- For odd q: an even power gives q^e+1 = 2 mod 4; an odd power factors as (q+1)*(odd).

namespace OMA.V2Lemmas

theorem v2_of_mod4 {x : ℕ} (h : x % 4 = 2) : padicValNat 2 x = 1 := by
  have hx : x = 2 * (x / 2) := by omega
  have hodd : ¬ 2 ∣ x / 2 := by omega
  rw [hx, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd hodd]

theorem v2_even_pow {q e : ℕ} (hq : Odd q) (he : Even e) : padicValNat 2 (q ^ e + 1) = 1 := by
  apply v2_of_mod4
  obtain ⟨k, rfl⟩ := he
  have h2 : q ^ 2 % 4 = 1 := by
    have : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq with ⟨t, rfl⟩; omega
    rw [Nat.pow_mod]; rcases this with h | h <;> rw [h]
  have : q ^ (k + k) % 4 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod, h2, one_pow]
    norm_num
  omega

theorem v2_odd_pow {q e : ℕ} (hq : Odd q) (he : Odd e) :
    padicValNat 2 (q ^ e + 1) = padicValNat 2 (q + 1) := by
  obtain ⟨k, rfl⟩ := he
  have hq1 : 1 ≤ q := hq.pos
  obtain ⟨H, hH⟩ := Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 k
  rw [one_pow] at hH
  have hk1 : 1 ≤ (q ^ 2) ^ k := Nat.one_le_pow _ _ (by positivity)
  have hq21 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have key : q ^ (2 * k + 1) + 1 = (q + 1) * (1 + q * (q - 1) * H) := by
    have e1 : ((q ^ 2) ^ k : ℤ) - 1 = ((q : ℤ) ^ 2 - 1) * H := by
      have := congrArg (Nat.cast : ℕ → ℤ) hH
      push_cast [Nat.cast_sub hk1, Nat.cast_sub hq21] at this
      exact this
    zify [hq1]
    rw [pow_succ, pow_mul]
    linear_combination (q : ℤ) * e1
  have hodd : ¬ 2 ∣ 1 + q * (q - 1) * H := by
    have : 2 ∣ q - 1 := by rcases hq with ⟨t, rfl⟩; omega
    obtain ⟨u, hu⟩ := this
    have h3 : 1 + q * (q - 1) * H = 2 * (q * u * H) + 1 := by rw [hu]; ring
    omega
  rw [key, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hodd, add_zero]

end OMA.V2Lemmas

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1.H2 := by
  intro n hn z hz a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq hq2 hqn hqz
  have hqo : Odd q := hq.odd_of_ne_two hq2
  exact ⟨fun he => OMA.V2Lemmas.v2_even_pow hqo he, fun ho => OMA.V2Lemmas.v2_odd_pow hqo ho⟩
