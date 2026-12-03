import OMAStatements.S_mo_29067

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hs hi
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have hab : a ≠ b := fun h => by rw [h, hb] at ha; omega
  have aux (a b : X) (h : a < b) : False := by
    letI : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨a,h⟩
    have hopen : IsOpen (f ⁻¹' {f b}) := (isOpen_discrete _).preimage hf
    have he : ∀ᶠ x in 𝓝 b, f x = f b := hopen.mem_nhds rfl
    obtain ⟨x, hxb, hx⟩ := ((frequently_lt_nhds b).and_eventually he).exists
    exact hxb.ne (hi hx)
  rcases lt_or_gt_of_ne hab with h|h
  · exact aux a b h
  · exact aux b a h
