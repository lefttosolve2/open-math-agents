import OMAStatements.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra hlt
  have hle : Order.cof (κ → ℕ) ≤ Cardinal.mk κ := not_lt.mp hlt
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hcard] at hle
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  have : Nonempty s := hs.nonempty.to_subtype
  have hinv : ∀ x : s, Function.invFun e (e x) = x :=
    Function.leftInverse_invFun e.injective
  obtain ⟨b, hb, hle'⟩ := hs (fun a => (Function.invFun e a).1 a + 1)
  have h1 := hle' (e ⟨b, hb⟩)
  simp only [hinv] at h1
  omega
