import OMAStatements.S_mo_121440

namespace OMA.P_mo_121440

open scoped TensorProduct

theorem solution : type_of% @OMA.S_mo_121440.main := by
  have h1 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
    norm_num
  have h2 : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi, Module.finrank_pi]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rintro ⟨e⟩
  have heq := e.finrank_eq
  omega

end OMA.P_mo_121440

theorem OMA.solution : type_of% @OMA.S_mo_121440.main :=
  OMA.P_mo_121440.solution
