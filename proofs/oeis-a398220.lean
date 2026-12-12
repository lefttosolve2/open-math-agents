import OMAStatements.S_oeis_a398220

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hsmall : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, ?_⟩
    intro x hx hmod
    have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
    have hxp := (hH x hx).1
    have heq : p = 1 ∨ p = x := (Nat.dvd_prime hxp).1 hdvd
    rcases heq with heq | heq
    · exact hp.ne_one heq
    · have hlt := (hH x hx).2
      omega
  · have hlt : H.card < p := by omega
    have hnotsub : ¬ Finset.range p ⊆ H.image (fun x => x % p) := by
      intro hsub
      have hc := Finset.card_le_card hsub
      have hi := Finset.card_image_le (s := H) (f := fun x => x % p)
      simp only [Finset.card_range] at hc
      omega
    obtain ⟨r, hr, hrnot⟩ := Finset.not_subset.mp hnotsub
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    intro x hx heq
    exact hrnot (Finset.mem_image.mpr ⟨x, hx, heq⟩)
