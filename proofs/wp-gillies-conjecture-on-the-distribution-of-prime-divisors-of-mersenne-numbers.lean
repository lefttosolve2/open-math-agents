import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution :
    type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdvd
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvd' : q ∣ 2 ^ p - 1 := by simpa [mersenne] using hdvd
  have h1le : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    rcases h2p with ⟨a, ha⟩
    rcases hdvd' with ⟨b, hb⟩
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
  have h2dvd : 2 ∣ q - 1 := by
    rcases hq_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd'
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have h2_ne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  have hord : orderOf (2 : ZMod q) = p := by
    have hd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hself
    · exact (h2_ne1 (orderOf_eq_one_iff.mp h1)).elim
    · exact hself
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h2q : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hqle : q ≤ 2 := Nat.le_of_dvd (by decide) h2q
    have hqge : 2 ≤ q := hq.two_le
    omega
  have hp_dvd : p ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hp_dvd
  have hq3 : 0 < q - 1 := by
    have := hq.two_le
    omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hq3 h2p_dvd
  exact ⟨h2p_dvd, by omega⟩
