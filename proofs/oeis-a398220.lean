import OMAStatements.S_oeis_a398220

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hle : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, fun x hx h0 => ?_⟩
    have hx' := hH x hx
    have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq hp hx'.1).1 hdvd
    omega
  · push Not at hle
    have hlt : (H.image fun x => x % p).card < (Finset.range p).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Finset.card_image_le.trans hcard.le) hle
    obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨r, Finset.mem_range.1 hr, fun x hx hxr => hrn ?_⟩
    exact Finset.mem_image.2 ⟨x, hx, hxr⟩
