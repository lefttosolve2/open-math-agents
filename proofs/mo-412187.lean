import OMAStatements.S_mo_412187
import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  refine ⟨fun f g => ?_, fun f g => ?_⟩
  · intro S
    refine ⟨Iso.refl _, ?_, ?_⟩
    · simp [S, OMA.S_mo_412187.inward, OMA.S_mo_412187.outward, Span.comp]
    · simp [S, OMA.S_mo_412187.inward, OMA.S_mo_412187.outward, Span.comp]
  · intro S
    refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩
    · simp [S, OMA.S_mo_412187.inward, OMA.S_mo_412187.outward, Span.comp]
    · simp [S, OMA.S_mo_412187.inward, OMA.S_mo_412187.outward, Span.comp]
