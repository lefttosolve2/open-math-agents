import OMAStatements.S_oeis_a398220

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hpn : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, fun x hx h0 => ?_⟩
    obtain ⟨hxp, hxlt⟩ := hH x hx
    have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hxp).1 hdvd with h1 | h1
    · exact hp.one_lt.ne' h1
    · omega
  · have hpn' : 2 ^ n < p := not_le.mp hpn
    by_contra hcon
    have hall : ∀ r < p, ∃ x ∈ H, x % p = r := by
      intro r hr
      by_contra hno
      exact hcon ⟨r, hr, fun x hx hxr => hno ⟨x, hx, hxr⟩⟩
    have hsub : Finset.range p ⊆ H.image (· % p) := by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := hall r (Finset.mem_range.1 hr)
      exact Finset.mem_image.2 ⟨x, hx, hxr⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := H) (f := (· % p))
    simp only [Finset.card_range] at h1
    omega
