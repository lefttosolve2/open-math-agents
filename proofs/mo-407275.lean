import OMAStatements.S_mo_407275
import Mathlib
open scoped Manifold ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_407275.main := by
  intro C S _ _ _ _ _ _ ⟨p,hp⟩ ⟨e⟩
  have h : e p ∈ (𝓘(ℝ, Fin 2 → ℂ)).boundary S := by
    rw [← Diffeomorph.image_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0) e]
    exact ⟨p, hp, rfl⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h
