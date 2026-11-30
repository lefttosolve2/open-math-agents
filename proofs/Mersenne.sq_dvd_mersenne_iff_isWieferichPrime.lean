import FormalConjectures.Wikipedia.Mersenne

/-! Works in `ZMod (p ^ 2)`: since `p ∣ 2^q - 1`, the element `x = 2^q - 1` satisfies `x ^ 2 = 0`,
so `2^(p - 1) = (1 + x)^m = 1 + m * x` in `ZMod (p ^ 2)` where `p - 1 = q * m` (`0 < m < p`). -/

theorem OMA.solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp hdvd
  unfold mersenne at hdvd ⊢
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hp3 : 3 ≤ p := by
    have := hp.two_le; by_contra h
    have : p = 2 := by omega
    subst this; have := dvd_pow_self 2 hq.ne_zero; omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hz : (2 : ZMod p) ^ q = 1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ q - 1) p).2 hdvd
    rw [Nat.cast_sub h1, sub_eq_zero] at this; exact_mod_cast this
  have hne1 : (2 : ZMod p) ≠ 1 := fun h => one_ne_zero (by linear_combination h : (1 : ZMod p) = 0)
  have hne0 : (2 : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  obtain ⟨m, hm⟩ : q ∣ p - 1 := orderOf_eq_prime hz hne1 ▸ ZMod.orderOf_dvd_card_sub_one hne0
  rw [IsWieferichPrime, isWieferichPrimeBase_iff_pow_modEq (by norm_num)]
  obtain ⟨k, hk⟩ := hdvd
  have h2q : (2 : ZMod (p ^ 2)) ^ q = 1 + (p : ZMod (p ^ 2)) * k := by
    have := congrArg ((↑) : ℕ → ZMod (p ^ 2)) (show 2 ^ q = 1 + p * k by omega)
    push_cast at this; exact this
  have hpow : ∀ n : ℕ, (1 + (p : ZMod (p ^ 2)) * k) ^ n = 1 + n * ((p : ZMod (p ^ 2)) * k) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff (p ^ 2) (p ^ 2)).2 dvd_rfl
      rw [pow_succ _ n, ih]; push_cast; linear_combination (n * k * k) * hp2
  have hiff : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] ↔ p ^ 2 ∣ m * (p * k) := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_zero_iff]
    push_cast; rw [hm, pow_mul, h2q, hpow m, add_eq_left]
  rw [hiff]
  refine ⟨fun h2 => ⟨hp, dvd_mul_of_dvd_right (hk ▸ h2) m⟩, fun ⟨_, hd⟩ => ?_⟩
  have hpmk : p ∣ m * k := (Nat.mul_dvd_mul_iff_left hp.pos).1 (by
    rw [← sq]; exact hd.trans (by ring_nf; exact dvd_rfl))
  obtain ⟨t, rfl⟩ : p ∣ k := (hp.dvd_mul.1 hpmk).resolve_left fun hpm => by
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
    have := Nat.le_of_dvd hm0 hpm
    have : m ≤ p - 1 := hm ▸ Nat.le_mul_of_pos_left m hq.pos
    omega
  exact ⟨t, by rw [hk]; ring⟩
