import OMAStatements.S_mo_407050

open OMA.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, by simp, ?_, ?_⟩
  · rw [dirac, LinearMap.ker_zero, finrank_top]
    simp [Sections, Fiber, Module.finrank_pi_fintype]
  · rintro ⟨σ, -, h, hz⟩
    have : σ = 0 := funext fun _ => hz
    simp [this] at h
