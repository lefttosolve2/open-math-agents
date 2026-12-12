import OMAStatements.S_oeis_a014865

/-! The closed form and least-prime argument are adapted from the previous
proof of A014865 on main. For even k, lifting the exponent gives at least
two extra factors of two on the left, but the right has only one. -/
open OMA.S_oeis_a014865 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a014865.main := by
  have cl k : 196 * s k + 15 + 14 * k = 15 ^ (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k => rw [s, pow_succ, ← ih]; ring
  have odd k (hk : IsTerm k) : Odd k := by
    apply not_even_iff_odd.mp
    intro he
    obtain ⟨t, ht⟩ := hk.2
    have e : 15 * (15^k - 1) = (14 * t + 1) * 14 * k := by
      have h := cl k
      rw [ht,pow_succ] at h
      have : 1 ≤ 15^k := Nat.one_le_pow _ _ (by decide)
      zify [this] at *
      linear_combination -h
    have v := congrArg (padicValNat 2) e
    have hk0 := hk.1
    have hg := padicValNat.pow_two_sub_one_ge (by decide : 1 < 15) (by decide) hk0.ne' he
    have hn := sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < (15:ℕ)) hk0.ne')
    have ht0 := padicValNat.eq_zero_of_not_dvd (p := 2) (n := 14*t+1) (by omega)
    rw [padicValNat.mul (by decide) hn, padicValNat.mul (by positivity) hk0.ne',
      padicValNat.mul (by positivity) (by decide), ht0] at v
    have : ¬2 ≤ padicValNat 2 14 := by rw [← padicValNat_dvd_iff_le (by decide)]; decide
    omega
  have factors k (hk : IsTerm k) (h1 : 1 < k) : 3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k := by
    have hp := minFac_prime h1.ne'
    have hpk := minFac_dvd k

    have := Fact.mk hp
    have h := congrArg (Nat.cast : ℕ → ZMod k.minFac) (cl k)
    push_cast [(ZMod.natCast_eq_zero_iff _ _).2 hpk, (ZMod.natCast_eq_zero_iff _ _).2 (hpk.trans hk.2)] at h
    have : k.minFac ∣ 3 * 5 * (2 * 7) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      by_cases h15 : (15 : ZMod k.minFac) = 0
      · linear_combination 14 * h15
      have := pow_gcd_eq_one.2 ⟨mul_left_cancel₀ h15 (by rw [mul_one, ← _root_.pow_succ']; simpa using h.symm),
        ZMod.pow_card_sub_one_eq_one h15⟩
      rw [gcd_eq_one_of_lt_minFac (n := k) (m := k.minFac - 1) (by have := hp.two_le; omega) (sub_one_lt hp.ne_zero), pow_one] at this
      linear_combination 15 * this
    simp only [hp.dvd_mul] at this
    have := (odd k hk).not_two_dvd_nat
    have := hp.two_le
    grind [dvd_prime, prime_two, prime_three, (by decide : Nat.Prime 5), (by decide : Nat.Prime 7)]
  refine ⟨odd, fun k hk h7 hpr => ?_, factors⟩
  specialize factors k hk (by omega)
  grind [dvd_prime]
