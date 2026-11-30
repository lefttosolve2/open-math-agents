import OMAStatements.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra h
  have hle : Order.cof (κ → ℕ) ≤ Cardinal.mk κ := not_lt.mp h
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  have hsk : Cardinal.mk s ≤ Cardinal.mk κ := hcard ▸ hle
  obtain ⟨emb⟩ := hsk
  have hne : Nonempty s := by
    obtain ⟨y, hy, _⟩ := hs (fun _ => 0)
    exact ⟨⟨y, hy⟩⟩
  let e : κ → s := Function.invFun emb
  have he : Function.Surjective e := Function.invFun_surjective emb.injective
  let g : κ → ℕ := fun a => (e a).1 a + 1
  obtain ⟨b, hb, hgb⟩ := hs g
  obtain ⟨a, ha⟩ := he ⟨b, hb⟩
  have h1 : g a ≤ b a := hgb a
  have h2 : g a = b a + 1 := by simp only [g, ha]
  omega
