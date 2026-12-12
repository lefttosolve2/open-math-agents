import OMAStatements.S_mo_407050

open OMA.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, ?_, ?_, ?_⟩
  · intro ε hε x
    have hx : x = () := Subsingleton.elim x ()
    rw [hx, dist_self]
    exact hε
  · have hker : LinearMap.ker dirac = ⊤ := by
      unfold dirac
      exact LinearMap.ker_zero
    rw [hker, finrank_top]
    have hdim : Module.finrank ℂ Sections = 2 := by
      unfold Sections Fiber
      rw [Module.finrank_pi_fintype]
      simp [finrank_euclideanSpace_fin]
    omega
  · rintro ⟨σ, _, hnorm, hzero⟩
    have hσ : σ = 0 := by
      funext x
      have hx : x = () := Subsingleton.elim x ()
      rw [hx]
      exact hzero
    rw [hσ, norm_zero] at hnorm
    norm_num at hnorm
