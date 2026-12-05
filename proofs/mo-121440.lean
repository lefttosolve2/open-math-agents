import OMAStatements.S_mo_121440

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have h1 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    simp [Module.finrank_prod]
  have h2 : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    simp [Module.finrank_tensorProduct]
  refine ⟨h1, h2, ?_⟩
  rintro ⟨e⟩
  have he := e.finrank_eq
  omega