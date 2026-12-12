import OMAReductions.R_oeis_a001605_R1

theorem OMA.solution : OMA.R_oeis_a001605_R1.H3 := by
  rintro _ q ⟨k, rfl⟩ hq h2 hd
  let : Fact q.Prime := ⟨hq⟩
  rw [Nat.fib_two_mul_add_one] at hd
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at hz
  have hn : (Nat.fib k : ZMod q) ≠ 0 := by
    intro h
    have hnext : (Nat.fib (k + 1) : ZMod q) = 0 := by
      simpa [h] using hz
    have hbad := Nat.eq_one_of_dvd_coprimes (Nat.fib_coprime_fib_succ k)
      ((ZMod.natCast_eq_zero_iff _ q).mp h) ((ZMod.natCast_eq_zero_iff _ q).mp hnext)
    exact hq.ne_one hbad
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn (eq_neg_of_add_eq_zero_left hz)
  have hodd := hq.mod_two_eq_one_iff_ne_two.mpr h2
  omega
