import OMAStatements.S_mo_412187

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_412187

theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  constructor
  · intro f g
    refine ⟨Iso.refl _, ?_, ?_⟩ <;> simp [Span.comp, inward, outward]
  · intro f g
    refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩ <;> simp [Span.comp, inward, outward]
