import OMAReductions.R_oeis_a355920_R1

-- OEIS A355920, descent of an exceptional prime to the gcd exponent.
-- Credit: @munichconnection

open OMA.S_oeis_a355920

private theorem lift_power {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (x : ZMod p) :
    ∃ y : ZMod p, y ^ n = x ^ Nat.gcd n (p - 1) := by
  have hg := Nat.gcd_pos_of_pos_left (p - 1) hn
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_pow hn.ne', zero_pow hg.ne']⟩
  have hp : p.Prime := Fact.out
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.gcd_dvd_right n (p - 1))
  have hpow := ZMod.pow_card_sub_one_eq_one hx
  rcases hle.eq_or_lt with he | hlt
  · exact ⟨1, by rw [one_pow, he, hpow]⟩
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
  have heq : n * m ≡ Nat.gcd n (p - 1) [MOD p - 1] := by
    rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hlt]
  refine ⟨x ^ m, ?_⟩
  rw [← pow_mul, mul_comm m n]
  exact pow_eq_pow_of_modEq heq hpow

theorem OMA.solution : OMA.R_oeis_a355920_R1.H1 := by
  intro n hn p hp
  obtain ⟨hprime, r, hr⟩ := hp
  let : Fact p.Prime := ⟨hprime⟩
  have hpos : 0 < n := by omega
  have hmiss : ∀ x y : ZMod p, x ^ Nat.gcd n (p - 1) + y ^ Nat.gcd n (p - 1) ≠ r := by
    intro x y hxy
    obtain ⟨u, hu⟩ := lift_power hpos x
    obtain ⟨v, hv⟩ := lift_power hpos y
    exact hr u v (by rw [hu, hv, hxy])
  refine ⟨?_, hprime, r, hmiss⟩
  have hg := Nat.gcd_pos_of_pos_left (p - 1) hpos
  by_contra hsmall
  have hc : Nat.gcd n (p - 1) = 1 ∨ Nat.gcd n (p - 1) = 2 := by omega
  rcases hc with h | h
  · exact hmiss r 0 (by simp [h])
  · obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p r
    exact hmiss a b (by rw [h, hab])
