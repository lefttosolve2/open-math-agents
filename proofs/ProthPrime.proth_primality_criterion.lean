import FormalConjectures.Wikipedia.ProthPrime

theorem OMA.solution : type_of% @ProthPrime.proth_primality_criterion := by
  rintro N ⟨k, _ | m, hk, _, hkn, rfl⟩
  · omega
  have : 0 < k * 2 ^ m := Nat.mul_pos hk.pos (by positivity)
  generalize hN : k * 2 ^ (m + 1) + 1 = N
  have h2 : N = 2 * (k * 2 ^ m) + 1 := by rw [← hN, pow_succ]; ring
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hp
    have hc : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    let ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
    exact ⟨a, by simpa [ha, ZMod.card, show (N - 1) / 2 = N / 2 by omega] using
      (quadraticChar_eq_pow_of_char_ne_two' hc a).symm⟩
  · by_contra hnp
    set q := N.minFac
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hqd := N.minFac_dvd
    have hsq := N.minFac_sq_le_self (by omega) hnp
    have : NeZero N := ⟨by omega⟩
    obtain ⟨_ | c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq
      (Odd.ne_two_of_dvd_nat ⟨_, h2⟩ hqd)
      (hqd.trans ((ZMod.natCast_eq_zero_iff _ _).mp (by
        push_cast
        rw [ZMod.natCast_zmod_val, ← pow_mul, show k * 2 ^ m = (N - 1) / 2 by omega, ha]
        simp)))
    · exact hq.ne_one (by simpa using hc)
    · have hb : 2 ^ (m + 1) + 1 ≤ q := by nlinarith
      nlinarith [Nat.mul_le_mul hb hb, Nat.mul_le_mul_right (2 ^ (m + 1)) hkn.le]
