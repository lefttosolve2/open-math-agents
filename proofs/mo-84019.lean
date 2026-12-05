import OMAStatements.S_mo_84019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  change y = Real.arcosh x ↔ _
  constructor
  · rintro rfl
    exact ⟨Real.arcosh_nonneg hx, Real.cosh_arcosh hx⟩
  · rintro ⟨hy, rfl⟩
    exact (Real.arcosh_cosh hy).symm
