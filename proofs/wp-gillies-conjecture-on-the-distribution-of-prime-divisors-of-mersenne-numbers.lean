import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdvd
  have hq2 : q ≠ 2 := by
    rintro rfl
    unfold mersenne at hdvd
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have hmod1 : 2 ^ p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod2 : (2 ^ p - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := (Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp hq2'
    exact hq2 this.symm
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
  have hpow1 : u ^ p = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hcast : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hu1 : u ≠ 1 := by
    intro h1
    have hval : (2 : ZMod q) = 1 := congr_arg Units.val h1
    have h10 : ((1 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr hval
      have h21 : (2 : ZMod q) - 1 = 1 := by norm_num
      rw [h21] at this
      simpa using this
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp h10)
  have hord : orderOf u = p := by
    have hd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hpow1
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hself
    · exact absurd (orderOf_eq_one_iff.mp h1) hu1
    · exact hself
  have hp_dvd : p ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
    rw [← hord, ← hcard]
    exact orderOf_dvd_card
  have h2_dvd : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq2
    · omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).mpr fun h => hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp h).symm
  have h2p : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hqpos : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hqpos h2p
  exact ⟨h2p, by omega⟩
