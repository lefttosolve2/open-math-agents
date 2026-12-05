import OMAStatements.S_mo_316655
import Mathlib

/-!
In Mathlib an immersion is by definition a preimmersion whose range is locally closed, and a
morphism is an immersion if and only if it factors as a closed immersion followed by an open
immersion. For a preimmersion the two conditions are therefore equivalent.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  constructor
  · intro h
    have h2 : IsImmersion f := IsImmersion.isImmersion_iff_exists.mpr h
    exact h2.isLocallyClosed_range
  · intro h
    have h2 : IsImmersion f := { toIsPreimmersion := hf, isLocallyClosed_range := h }
    exact IsImmersion.isImmersion_iff_exists.mp h2
