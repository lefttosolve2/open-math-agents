import OMAStatements.S_oeis_a398220

open OMA.S_oeis_a398220


theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcardH hxH p hp
  by_cases hp_le : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, ?_⟩
    intro x hx hmod
    have hx' := hxH x hx
    have hp_dvd_x : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
    have hpx : p = x := (Nat.prime_dvd_prime_iff_eq hp hx'.1).mp hp_dvd_x
    exact (ne_of_gt (hp_le.trans_lt hx'.2)) hpx.symm
  · have hp_gt : 2 ^ n < p := not_le.mp hp_le
    have hcard : H.card < p := by
      rw [hcardH]
      exact hp_gt
    have himg : (H.image (fun x => x % p)).card < p := by
      calc
        (H.image (fun x => x % p)).card ≤ H.card := Finset.card_image_le
        _ < p := hcard
    have hproper : (H.image (fun x => x % p)).card < (Finset.range p).card := by
      simpa using himg
    obtain ⟨r, hr_range, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hproper
    refine ⟨r, ?_, ?_⟩
    · simpa using hr_range
    · intro x hx hxr
      exact hr_not (Finset.mem_image.mpr ⟨x, hx, hxr⟩)
