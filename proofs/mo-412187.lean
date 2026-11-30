import OMAStatements.S_mo_412187

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_412187

theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  constructor
  · intro f g
    exact ⟨Iso.refl _, by simp [Span.comp, inward, outward], by simp [Span.comp, inward, outward]⟩
  · intro f g
    exact ⟨pushoutIsoUnopPullback f g,
      by simp [Span.comp, inward, outward, pushoutIsoUnopPullback_inl_hom f g],
      by simp [Span.comp, inward, outward, pushoutIsoUnopPullback_inr_hom f g]⟩
