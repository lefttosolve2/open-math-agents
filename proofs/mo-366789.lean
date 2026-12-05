import OMAStatements.S_mo_366789

open OMA.S_mo_366789

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  have hV : J ∈ {J | InV J} := ⟨rfl, rfl⟩
  rw [h] at hV
  obtain ⟨_, U, W, _, _, hev, hU, hW⟩ := hV
  have h1 : Dt (Dt U) J.base = 1 := congrArg Coords.tt hU
  have h2 : Dt W J.base = 0 := congrArg Coords.t hW
  have he : Dt U =ᶠ[nhds J.base] W := hev.mono fun p hp => hp.1
  have h3 : Dt (Dt U) J.base = Dt W J.base := by
    unfold Dt at he ⊢
    show fderiv ℝ _ J.base (1, 0) = fderiv ℝ W J.base (1, 0)
    rw [he.fderiv_eq]
  rw [h1, h2] at h3
  exact one_ne_zero h3
