import FormalConjectures.Wikipedia.Mersenne

/-! Lifting the exponent: `v_p(2^(p-1) - 1) = v_p(2^q - 1) + v_p(m)` with `p - 1 = q * m`, `p ∤ m`. -/

theorem OMA.solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp hdvd
  have := Fact.mk hp
  have := Fact.mk hq
  have ho := (mersenne_odd.2 hq.ne_zero).of_dvd_nat hdvd
  unfold mersenne at *
  have h1 := Nat.one_lt_two_pow hq.ne_zero
  have hz : (2 : ZMod p) ^ q = 1 := by
    simpa [sub_eq_zero, h1.le] using (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  have h0 : (2 : ZMod p) ≠ 0 := fun h => by simp [h, hq.ne_zero] at hz
  obtain ⟨m, hm⟩ := orderOf_eq_prime hz
    (fun h => one_ne_zero (by linear_combination h : (1 : ZMod p) = 0)) ▸ ZMod.orderOf_dvd_card_sub_one h0
  have m0 : m ≠ 0 := by rintro rfl; have := hp.two_le; omega
  have := padicValNat.pow_sub_pow ho h1 hdvd
    (fun h => h0 (by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).2 (hp.dvd_of_dvd_pow h))) m0
  rw [one_pow, padicValNat.eq_zero_of_not_dvd (n := m) (Nat.not_dvd_of_pos_of_lt (by omega)
    ((Nat.le_mul_of_pos_left m hq.pos).trans_lt (hm ▸ Nat.sub_one_lt hp.ne_zero))), add_zero] at this
  rw [IsWieferichPrime, isWieferichPrimeBase_iff, hm, pow_mul, padicValNat_dvd_iff, padicValNat_dvd_iff, this]
  have := Nat.one_lt_pow m0 h1
  simp [hp]
  omega
