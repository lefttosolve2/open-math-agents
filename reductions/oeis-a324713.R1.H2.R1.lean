import OMAReductions.R_oeis_a324713_R1

-- Credit: @billylubanski
-- Remove the full component supported on S = sigma(3^e), not only a single S.
-- After cancellation, the reduced numerator of sigma(S*t)/(2*3^e*t)
-- must divide the complementary factor and hence be coprime to 3*S*t.
namespace OMA.R_oeis_a324713_R1_H2_R1
open ArithmeticFunction

-- Every prime in S occurs to exactly its multiplicity in S.
def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → e % 2 = 0 → e ≠ 4 →
    let S := sigma 1 (3^e)
    let A := sigma 1 S
    let B := 2 * 3^e
    let g := Nat.gcd A B
    ∀ w : ℕ, Odd (A/g*w) → (3*S).Coprime (A/g*w) →
      sigma 1 (A/g*w) ≠ B/g*w

-- At least one prime in S occurs to a higher multiplicity.
def H2 : Prop :=
  ∀ e : ℕ, 2 ≤ e → e % 2 = 0 →
    let S := sigma 1 (3^e)
    ∀ t : ℕ, 1 < t → Odd t → ¬ 3 ∣ t →
      (∀ p : ℕ, p.Prime → p ∣ t → p ∣ S) →
      let A := sigma 1 (S*t)
      let B := 2 * 3^e * t
      let g := Nat.gcd A B
      ∀ w : ℕ, Odd (A/g*w) → (3*(S*t)).Coprime (A/g*w) →
        sigma 1 (A/g*w) ≠ B/g*w

lemma separate (s k : ℕ) (hk : 0 < k) :
    ∃ t u : ℕ, k = t*u ∧ s.Coprime u ∧
      (∀ p : ℕ, p.Prime → p ∣ t → p ∣ s) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hc : s.Coprime k
    · exact ⟨1,k,by simp,hc,fun p hp h => (hp.not_dvd_one h).elim⟩
    obtain ⟨p,hp,hps,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨v,hv⟩ := hpk
    have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hv; omega)
    have hvk : v < k := by
      rw [hv]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hv0
    obtain ⟨t,u,htu,hcu,hp'⟩ := ih v hvk hv0
    refine ⟨p*t,u,by rw [hv,htu,mul_assoc],hcu,?_⟩
    intro q hq h
    rcases hq.dvd_mul.mp h with h | h
    · exact h.trans hps
    · exact hp' q hq h

lemma reduced (A B x y : ℕ) (hb : 0 < B) (he : A*x = B*y) :
    let g := Nat.gcd A B
    ∃ w : ℕ, y = A/g*w ∧ x = B/g*w := by
  let g := Nat.gcd A B
  have hg : 0 < g := Nat.gcd_pos_of_pos_right A hb
  have cop : (A/g).Coprime (B/g) := Nat.coprime_div_gcd_div_gcd hg
  have hb' : 0 < B/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right A B)) hg
  have he' : (A/g)*x = (B/g)*y := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left A B),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)]
    exact he
  obtain ⟨w,hw⟩ := cop.symm.dvd_of_dvd_mul_left (show B/g ∣ (A/g)*x from ⟨y,he'⟩)
  refine ⟨w,?_,hw⟩
  apply Nat.mul_left_cancel hb'
  rw [← he',hw]
  ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.lean#L25-L100 (via LTS Wiki)
-- The three congruence lemmas and the first cofactor argument below
-- are adapted from @Alewawa.
private theorem sigma_three_pow_succ (e : ℕ) :
    sigma 1 (3 ^ (e + 1)) = 3 * sigma 1 (3 ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_three,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

private theorem sigma_three_pow_mod_three (e : ℕ) :
    sigma 1 (3 ^ e) % 3 = 1 := by
  cases e with
  | zero => simp
  | succ e => rw [sigma_three_pow_succ]; omega

private theorem sigma_three_pow_mod_four (e : ℕ) :
    sigma 1 (3 ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_three_pow_succ]
    split at ih <;> split <;> omega

lemma first_cofactor (n : ℕ) (hn : n.Perfect) (hr : n % 36 = 9) :
    ∃ e k : ℕ, 2 ≤ e ∧ e % 2 = 0 ∧ Odd k ∧ ¬ 3 ∣ k ∧
      sigma 1 (sigma 1 (3^e)*k) = 2*3^e*k := by
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdiv : 3 ∣ n := by omega
  let e := n.factorization 3
  let m := n / 3 ^ e
  have he : 1 ≤ e := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp hdiv
  have hnm : 3 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hmdiv : m ∣ n := Nat.ordCompl_dvd n 3
  have hm3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
  have hcop : (3 ^ e).Coprime m := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left e
  have hsig : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

  let s := sigma 1 (3 ^ e)
  have hmul : s * sigma 1 m = (2 * 3 ^ e) * m := by
    calc
      s * sigma 1 m = sigma 1 (3 ^ e * m) :=
        (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = 2 * (3 ^ e * m) := by rw [hnm, hsig]
      _ = (2 * 3 ^ e) * m := by rw [Nat.mul_assoc]

  have hmod4 : s % 4 = if e % 2 = 0 then 1 else 0 := sigma_three_pow_mod_four e
  have heven : e % 2 = 0 := by
    by_contra h
    have hs4 : 4 ∣ s := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [h] using hmod4)
    have htwo : s * sigma 1 m = 2 * n := by
      rw [hmul, Nat.mul_assoc, hnm]
    have hn4 : 4 ∣ 2 * n := htwo ▸ dvd_mul_of_dvd_left hs4 _
    have hodd := Nat.odd_iff.mp hnodd
    omega

  have hs2 : ¬ 2 ∣ s := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hs4 : s % 4 = 1 := by simpa [heven] using hmod4
    omega
  have hmod3 : s % 3 = 1 := sigma_three_pow_mod_three e
  have hs3 : ¬ 3 ∣ s := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod3]
    decide
  have hscoprime : s.Coprime (2 * 3 ^ e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hs2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hs3).symm.pow_right e)
  have hsdvd : s ∣ (2 * 3 ^ e) * m := hmul ▸ dvd_mul_right s (sigma 1 m)
  obtain ⟨k, hk⟩ := hscoprime.dvd_of_dvd_mul_left hsdvd
  have hkdiv : k ∣ m := hk ▸ dvd_mul_left k s
  have hkodd := hnodd.of_dvd_nat (hkdiv.trans hmdiv)
  have hk3 : ¬ 3 ∣ k := fun h => hm3 (h.trans hkdiv)
  have hspos : 0 < s := by omega
  have hcofactor : sigma 1 (s * k) = (2 * 3 ^ e) * k := by
    rw [hk] at hmul
    apply Nat.mul_left_cancel hspos
    calc
      s * sigma 1 (s * k) = (2 * 3 ^ e) * (s * k) := hmul
      _ = s * ((2 * 3 ^ e) * k) := by ac_rfl
  exact ⟨e,k,by omega,heven,hkodd,hk3,hcofactor⟩

lemma ratio_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    sigma 1 a * b ≤ sigma 1 b * a := by
  have h := Nat.abundancyIndex_le_of_dvd hb.ne' hd
  rw [Nat.abundancyIndex, Nat.abundancyIndex, div_le_div_iff₀ (by exact_mod_cast ha)
      (by exact_mod_cast hb)] at h
  rw [sigma_one_apply, sigma_one_apply]
  exact_mod_cast h

-- For e=4 with no extra factor of 11, the reduced equation is
-- sigma(133*w) = 162*w. A single 7 would introduce an extra factor of 4,
-- whereas 7^2 * 19 has abundancy index 1140/931 > 162/133.
lemma no_four (w : ℕ) (ho : Odd (133*w)) (eq : sigma 1 (133*w) = 162*w) : False := by
  have ho' := Nat.odd_iff.mp ho
  have hp7 : Nat.Prime 7 := by decide
  have h7 : sigma 1 7 = 8 := by
    have h := sigma_one_apply_prime_pow (i := 1) hp7
    norm_num [Finset.sum_range_succ] at h
    exact h
  have h19 : sigma 1 19 = 20 := by
    have h := sigma_one_apply_prime_pow (i := 1) (show Nat.Prime 19 by decide)
    norm_num [Finset.sum_range_succ] at h
    exact h
  have hw : 7 ∣ w := by
    by_contra h
    have hc : Nat.Coprime 7 (19*w) :=
      (show Nat.Coprime 7 19 by decide).mul_right (hp7.coprime_iff_not_dvd.mpr h)
    rw [show 133*w = 7*(19*w) by ring,
      isMultiplicative_sigma.map_mul_of_coprime hc,h7] at eq
    omega
  have h931 : sigma 1 931 = 1140 := by
    rw [show 931 = 7^2 * 19 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7^2) 19 by decide),
      h19, sigma_one_apply_prime_pow hp7]
    norm_num [Finset.sum_range_succ]
  have hd : 931 ∣ 133*w := by
    rw [show 931 = 133*7 by decide]
    exact mul_dvd_mul_left 133 hw
  have hpos : 0 < 133*w := by omega
  have bound := ratio_bound (by decide : 0 < 931) hpos hd
  rw [h931, eq] at bound
  omega

theorem main : H1 → H2 → OMA.R_oeis_a324713_R1.H2 := by
  intro h1 h2 n hn hr
  obtain ⟨e,k,he,heven,hk,hk3,hσ⟩ := first_cofactor n hn hr
  let s := sigma 1 (3^e)
  have hk0 : 0 < k := by have := Nat.odd_iff.mp hk; omega
  obtain ⟨t,u,htu,hcu,hpr⟩ := separate s k hk0
  have htd : t ∣ k := ⟨u,htu⟩
  have hud : u ∣ k := ⟨t,by rw [htu,mul_comm]⟩
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos htd hk0
  have ht3 : ¬ 3 ∣ t := fun h => hk3 (h.trans htd)
  have hu3 : ¬ 3 ∣ u := fun h => hk3 (h.trans hud)
  have htu' : t.Coprime u := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpu
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpr p hp hpt,hpu⟩) hcu
  have hc := hcu.mul_left htu'
  have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hu3).mul_left hc
  have hσ' : sigma 1 (s*t) * sigma 1 u = 2 * 3^e * t * u := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, mul_assoc s,
      mul_assoc (2*3^e), ← htu]
    exact hσ
  obtain ⟨w,hw,hwe⟩ := reduced _ _ _ _ (by positivity) hσ'
  have hu := hk.of_dvd_nat hud
  rw [hw] at hu hc3 hwe
  by_cases h : t = 1
  · subst t
    simp only [mul_one] at hu hc3 hwe
    by_cases h4 : e = 4
    · subst e
      have hs : s = 121 := by
        dsimp only [s]
        rw [sigma_one_apply_prime_pow Nat.prime_three]
        norm_num [Finset.sum_range_succ]
      have h121 : sigma 1 121 = 133 := by
        rw [show 121 = 11^2 by decide, sigma_one_apply_prime_pow (show Nat.Prime 11 by decide)]
        norm_num [Finset.sum_range_succ]
      rw [hs,h121] at hu hwe
      exact no_four w hu hwe
    · exact h1 e he heven h4 w hu hc3 hwe
  · exact h2 e he heven t (by omega) (hk.of_dvd_nat htd) ht3 hpr w hu hc3 hwe

end OMA.R_oeis_a324713_R1_H2_R1
