import OMAStatements.S_mo_478017
import Mathlib

open OMA.S_mo_478017

/-- With both deterministic unknowns zero, every displayed term vanishes,
including the random integrands of both perturbation terms. -/
theorem OMA.solution : type_of% @OMA.S_mo_478017.main := by
  intro Ω 𝕜 _ _ _ _ μ _ m n r P D x hP hD hx hE hED hcenter hsymm
  refine ⟨0, 0, ?_, ?_⟩ <;> ext i j <;> simp [meanM]
