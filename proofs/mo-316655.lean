import OMAStatements.S_mo_316655
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  constructor
  · intro h
    exact ((IsImmersion.isImmersion_iff_exists (f := f)).2 h).isLocallyClosed_range
  · intro h
    have : IsImmersion f := { hf with isLocallyClosed_range := h }
    exact (IsImmersion.isImmersion_iff_exists (f := f)).1 this
