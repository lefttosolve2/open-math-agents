import OMAStatements.S_oeis_a398220

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hle : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, ?_⟩
    intro x hx hmod
    obtain ⟨hx_prime, hx_gt⟩ := hH x hx
    have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
    rcases hx_prime.eq_one_or_self_of_dvd p hdvd with hp1 | hpx
    · exact hp.ne_one hp1
    · omega
  · have hlt : (H.image (fun x => x % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc (H.image (fun x => x % p)).card ≤ H.card := Finset.card_image_le
        _ = 2 ^ n := hcard
        _ < p := by omega
    have hsub : H.image (fun x => x % p) ⊆ Finset.range p := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt x hp.pos)
    obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
    intro x hx hmod
    exact hr_not (Finset.mem_image.mpr ⟨x, hx, hmod⟩)
