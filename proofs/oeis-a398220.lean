import OMAStatements.S_oeis_a398220

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hH hprime p hp
  by_cases hsmall : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, fun x hx hmod => ?_⟩
    obtain ⟨hxprime, hxl⟩ := hprime x hx
    rcases (Nat.dvd_prime hxprime).mp (Nat.dvd_of_mod_eq_zero hmod) with hh | hh
    · exact hp.ne_one hh
    · omega
  · classical
    let R := H.image (· % p)
    have hc : R.card < (Finset.range p).card := by
      simp only [Finset.card_range]
      exact (Finset.card_image_le (s := H)).trans_lt (by omega)
    obtain ⟨r, hr, hrR⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨r, Finset.mem_range.mp hr, fun x hx he => hrR (Finset.mem_image.mpr ⟨x, hx, he⟩)⟩
