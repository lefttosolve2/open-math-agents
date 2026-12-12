import OMAStatements.S_mo_383941
import Mathlib.CategoryTheory.Limits.Elements

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_383941.main := by
  intro C _ F
  constructor
  · intro h
    letI := (Functor.Elements.hasInitial_iff_isRepresentable F).mpr h
    infer_instance
  · intro h
    letI := h
    exact (Functor.Elements.hasInitial_iff_isRepresentable F).mp
      (hasInitial_of_hasTerminal_op (C := F.Elements))
