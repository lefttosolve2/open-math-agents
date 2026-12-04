import OMAStatements.S_mo_121440
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have hp : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    simp [Module.finrank_prod]
  have ht : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    simp [Module.finrank_tensorProduct]
  refine ⟨hp, ht, ?_⟩
  rintro ⟨e⟩
  have he := e.finrank_eq
  rw [hp, ht] at he
  omega
