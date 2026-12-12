import OMAReductions.R_oeis_a253176_R2

namespace TwinCert


/-- Proth's certificate under the bound that excludes two prime factors of size `2^k + 1`. -/
private theorem plus_certificate_iff_prime {N A k : ℕ} (hN : N = A * 2 ^ k + 1)
    (hA : Odd A) (hk : 1 ≤ k) (hbound : N < (2 ^ k + 1) ^ 2) :
    (∃ a : ZMod N, a ^ ((N - 1) / 2) = -1) ↔ N.Prime := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [pow_succ, ← mul_assoc] at hN
  have hApos : 0 < A := by obtain ⟨c, hc⟩ := hA; omega
  have hpos : 0 < A * 2 ^ j := Nat.mul_pos hApos (by positivity)
  have hNodd : ¬ 2 ∣ N := by omega
  have hNgt : 2 < N := by omega
  constructor
  · rintro ⟨a, ha⟩
    by_contra hprime
    let p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ N := Nat.minFac_dvd N
    have hpne : p ≠ 2 := by
      intro h
      exact hNodd (h ▸ hpdvd)
    let : Fact p.Prime := ⟨hp⟩
    let : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    let f : ZMod N →+* ZMod p := ZMod.castHom hpdvd (ZMod p)
    let b := (f a) ^ A
    have hbhalf : b ^ (2 ^ j) = -1 := by
      have h := congrArg f ha
      simp only [map_pow, map_neg, map_one] at h
      have hexp : (N - 1) / 2 = A * 2 ^ j := by omega
      simpa only [hexp, pow_mul, b] using h
    have hbfull : b ^ (2 ^ (j + 1)) = 1 := by
      rw [pow_succ (2 : ℕ) j, pow_mul, hbhalf, neg_one_sq]
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord : orderOf b = 2 ^ (j + 1) :=
      orderOf_eq_prime_pow (x := b) (p := 2)
        (by rw [hbhalf]; exact ZMod.neg_one_ne_one) hbfull
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at hbfull
      exact zero_ne_one hbfull
    have hdiv : 2 ^ (j + 1) ∣ p - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)
    have hpge : 2 ^ (j + 1) + 1 ≤ p := by
      have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hdiv
      omega
    have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hprime
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hpge 2).trans hpsq)) hbound
  · intro hprime
    let : Fact N.Prime := ⟨hprime⟩
    have hchar : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hchar
    refine ⟨a, ?_⟩
    have h := quadraticChar_eq_pow_of_char_ne_two' hchar a
    rw [ha, Int.cast_neg, Int.cast_one, ZMod.card] at h
    rw [show (N - 1) / 2 = N / 2 by omega]
    exact h.symm

end TwinCert

theorem OMA.solution : OMA.R_oeis_a253176_R2.H1 := @TwinCert.plus_certificate_iff_prime
