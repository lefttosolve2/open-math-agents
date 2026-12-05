import OMAStatements.S_mo_121440
import Mathlib

open scoped TensorProduct

 theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  constructor
  · simp
  constructor
  · simp
  · intro h
    obtain ⟨e⟩ := h
    have hd : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) =
        Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) :=
      LinearEquiv.finrank_eq e
    simp at hd
