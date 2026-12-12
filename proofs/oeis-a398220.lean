import OMAStatements.S_oeis_a398220

/-!
If p is at most 2 ^ n, then every element of H is a prime larger than p, so no element is
divisible by p and the residue 0 is not used. If p is larger than 2 ^ n, then H has fewer
than p elements, so its residues modulo p cannot cover all p classes.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hle : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, fun x hx h0 => ?_⟩
    obtain ⟨hxp, hxgt⟩ := hH x hx
    have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq hp hxp).1 hdvd
    omega
  · by_contra hcon
    push_neg at hcon
    have hsub : Finset.range p ⊆ H.image (· % p) := by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := hcon r (Finset.mem_range.1 hr)
      exact Finset.mem_image.2 ⟨x, hx, hxr⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := H) (f := (· % p))
    rw [Finset.card_range] at h1
    omega
