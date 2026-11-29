import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro p q e hp hp2 hsq
  by_cases he : p ∣ e
  · exact Or.inl he
  right
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  let x : ZMod (p^2) := q
  have hsum := (ZMod.natCast_eq_zero_iff _ _).2 hsq
  have hneg : x^e = -1 := by
    change (q : ZMod (p^2))^e = -1
    push_cast at hsum
    linear_combination hsum
  have hpow : x^(e*2) = 1 := by simp [pow_mul, hneg]
  have hx : IsUnit x := (isUnit_pow_iff (Nat.mul_ne_zero he0 (by decide : 2 ≠ 0))).1
    (hpow ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hx
  have hd : orderOf u ∣ e*2 := orderOf_dvd_of_pow_eq_one (by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hpow)
  have hc : (orderOf u).Coprime p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases hp.dvd_mul.mp (dvd_trans h hd) with h | h
    · exact he h
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))).symm
  have ht := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at ht
  have hfinal := orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left ht)
  have hcast : ((q^(p-1) : ℕ) : ZMod (p^2)) = (1 : ℕ) := by
    simpa only [Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val, Units.val_one, hu, x]
      using congrArg Units.val hfinal
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  have hlarge := hp.two_le
  rwa [Nat.mod_eq_of_lt (by nlinarith : 1 < p^2)] at hmod
