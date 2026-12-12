import OMAReductions.R_oeis_a347770_R1_H1_R1_H2_R1

-- Step oeis-a347770.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a347770.R1.H1.R1.H2.R1
-- Credit: @survexman

open OMA.S_oeis_a347770 OMA.R_oeis_a347770_R1 ArithmeticFunction

private lemma factor_three' (N : ℕ) (h : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases h3 : p % 4 = 3
    · exact ⟨p,hp,hpn,h3⟩
    obtain ⟨b,rfl⟩ := hpn
    have hb0 : 0 < b := by
      by_contra! hh
      simp [show b = 0 by omega] at h
    have hb : b < p*b := by nlinarith [hp.two_le]
    rw [Nat.mul_mod] at h
    have h4 : b % 4 = 3 := by
      have hp4 := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases (p % 4) <;> omega
    obtain ⟨q,hq,hd,hq4⟩ := ih b hb h4
    exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hq4⟩

private lemma geometric' (k : ℕ) :
    (∑ j ∈ Finset.range k, 2^j : ℕ) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The case `t ≥ 1`: a prime `p ≡ 3 (mod 4)` dividing `2^(2t+1) - 1` sees `2` as a square,
hence `-1` as a square from `x² + 2Y² ≡ 0`. -/
private lemma large_t (m t r : ℕ) (ht : 1 ≤ t) (_hm : Odd m) (hs : IsSquare m) (hr : Odd r)
    (hc : m.Coprime (s m)) (hform : s m = 2 ^ (4*t+1) * r^2) (hcycle : s (s m) = m) : False := by
  have hsum : ∑ d ∈ (s m).divisors, d = m + s m := by
    rw [sigma_eq, hcycle, add_comm]
  have hdiv : 2^(4*t+2)-1 ∣ m + s m := by
    rw [← hsum, hform, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr (hr.pow)).pow_left _), sigma_one_apply_prime_pow Nat.prime_two]
    have hg := geometric' (4*t+2)
    have e : 2^(4*t+2)-1 = ∑ j ∈ Finset.range (4*t+2), 2^j := by omega
    rw [e]
    exact dvd_mul_right _ _
  have hN : 2^(2*t+1)-1 ∣ 2^(4*t+2)-1 := by
    have := Nat.sub_dvd_pow_sub_pow (2^(2*t+1)) 1 2
    rwa [one_pow, ← pow_mul, show (2*t+1)*2 = 4*t+2 by ring] at this
  have h4 : 4 ∣ 2^(2*t+1) := (pow_dvd_pow 2 (show 2 ≤ 2*t+1 by omega))
  have hpos : 0 < 2^(2*t+1) := by positivity
  obtain ⟨p, hp, hpN, hp3⟩ := factor_three' (2^(2*t+1)-1) (by omega)
  have := Fact.mk hp
  have hpd := hpN.trans (hN.trans hdiv)
  obtain ⟨x, hx⟩ := hs
  -- casts
  have h2 : ((2:ℕ) : ZMod p)^(2*t+1) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ p).mpr hpN
    rw [Nat.cast_sub (by omega), sub_eq_zero] at this
    simpa using this
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp3
  have two_ne : ((2:ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hsum0 : ((m + s m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpd
  set w : ZMod p := ((2:ℕ) : ZMod p)^(t+1) * ((2:ℕ) : ZMod p)^(2*t) * (r : ZMod p) with hw
  have hw2 : w^2 = ((s m : ℕ) : ZMod p) := by
    rw [hform]
    push_cast
    have e : (2 : ZMod p)^(4*t+1) = (2 : ZMod p)^(6*t+2) := by
      have h2' : (2 : ZMod p)^(2*t+1) = 1 := by simpa using h2
      rw [show 6*t+2 = (4*t+1) + (2*t+1) by ring, pow_add (2 : ZMod p) (4*t+1) (2*t+1), h2',
        mul_one]
    rw [e, hw]
    push_cast
    ring
  have hxw : (x : ZMod p)^2 + w^2 = 0 := by
    rw [hw2]
    push_cast at hsum0 ⊢
    rw [← hsum0, hx]
    push_cast
    ring
  have hwne : w ≠ 0 := by
    intro h0
    have hr0 : (r : ZMod p) = 0 := by
      rw [hw] at h0
      have two_ne' : (2 : ZMod p) ≠ 0 := by simpa using two_ne
      simpa [two_ne'] using h0
    have hx0 : (x : ZMod p) = 0 := by
      rw [h0] at hxw
      simpa using hxw
    rw [ZMod.natCast_eq_zero_iff] at hr0 hx0
    have d1 : p ∣ m := hx ▸ dvd_mul_of_dvd_left hx0 x
    have d2 : p ∣ s m := by
      rw [hform]
      exact dvd_mul_of_dvd_right (dvd_pow hr0 two_ne_zero) _
    have := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd d1 d2 : p ∣ 1)
    exact hp.one_lt.ne' this
  have hsq : IsSquare (-1 : ZMod p) := by
    have hx2 : (x : ZMod p)^2 = -w^2 := by linear_combination hxw
    refine ⟨(x : ZMod p) / w, ?_⟩
    rw [← sq, div_pow, hx2, neg_div, div_self (pow_ne_zero 2 hwne)]
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3

theorem OMA.solution : OMA.R_oeis_a347770_R1_H1_R1_H2_R1.H1 := by
  intro m t r ht hm hs hr hc hform hcycle
  exact large_t m t r ht hm hs hr hc hform hcycle
