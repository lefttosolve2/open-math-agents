import OMAReductions.R_oeis_a397683_R1

theorem OMA.solution : OMA.R_oeis_a397683_R1.H3 := by
  intro k hk
  unfold OMA.S_oeis_a397683.f
  rw [if_neg (Nat.one_lt_pow (by omega) (by norm_num)).ne', Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro x - ⟨hx, hx1, hord⟩
  have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have : ¬ 3 ∣ x := fun h => by simpa [hx] using Nat.dvd_gcd h h3
  have : ¬ 3 ∣ x + 1 := fun h => by simpa [hx1] using Nat.dvd_gcd h h3
  have : x % 3 = 1 := by omega
  have h := dvd_sub_pow_of_dvd_sub (show (3 : ℤ) ∣ (x : ℤ) - 1 by omega) (k - 1)
  rw [Nat.sub_add_cancel hk, one_pow] at h
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ k)).2 (by exact_mod_cast h)
  push_cast at h0
  have hmap := congrArg (ZMod.castHom h3 (ZMod 3)) (pow_orderOf_eq_one ((x + 1 : ℕ) : ZMod (3 ^ k)))
  simp only [map_pow, map_natCast, map_one] at hmap
  rw [show ((x + 1 : ℕ) : ZMod 3) = -1 by
    rw [← ZMod.natCast_mod, show (x + 1) % 3 = 2 by omega]; decide] at hmap
  exact Nat.not_even_iff_odd.2 (hord ▸ Odd.of_dvd_nat (Odd.pow (by decide))
    (orderOf_dvd_of_pow_eq_one (sub_eq_zero.1 h0)))
    ((neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).1 hmap)
