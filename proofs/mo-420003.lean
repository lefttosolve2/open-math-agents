import OMAStatements.S_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  by_contra h
  push Not at h
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h v hv0 hv
  have hle : Module.finrank ℂ (Fin 3 → ℂ) ≤ Module.finrank ℂ (Fin 2 → ℂ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp at hle
