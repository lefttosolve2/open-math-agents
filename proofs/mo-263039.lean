import OMAStatements.S_mo_263039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have h0 : ∑ i, r i • T i = 0 := by
      ext x
      simpa using hT x
    obtain ⟨k, a, U, hx, hr⟩ := h h0
    refine ⟨k, a, U, hr, fun i x => ?_⟩
    rw [hx i]
    simp
  · intro h l f x hfx
    obtain ⟨k, a, U, hr, hx⟩ := h l f x (fun y => by
      have := congrArg (fun g : M →ₗ[R] M => g y) hfx
      simpa using this)
    refine ⟨k, a, U, fun i => ?_, hr⟩
    ext y
    rw [hx i y]
    simp
