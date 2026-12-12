import OMAReductions.R_oeis_a164512_R1

theorem OMA.solution : OMA.R_oeis_a164512_R1.H1 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  intro p q hp hgt hq hdiv
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have he : (2 : ZMod q) ^ p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (mersenne p) q).mpr hdiv
    have h := congrArg (fun n : ℕ => (n : ZMod q)) (succ_mersenne p).symm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, hz, zero_add] using h
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact zero_ne_one he
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hn htwo
  have hord : orderOf (2 : ZMod q) = p := by
    apply orderOf_eq_prime he
    intro h
    have h1 : (1 : ZMod q) + 1 = 1 + 0 := by rw [one_add_one_eq_two, h, add_zero]
    exact one_ne_zero (add_left_cancel h1)
  refine ⟨hord, (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hgt.ne')).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hq.even_sub_one hq2)) ?_⟩
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hn
