import OMAStatements.S_mo_121440
import Mathlib

/-!
Dimension count: 2 + 3 = 5 and 2 * 3 = 6; a linear equivalence preserves finrank.
-/

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have h5 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have h6 : Module.finrank ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) = 6 := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]
  refine ⟨h5, h6, ?_⟩
  rintro ⟨e⟩
  have := e.finrank_eq
  rw [h5, h6] at this
  exact absurd this (by norm_num)
