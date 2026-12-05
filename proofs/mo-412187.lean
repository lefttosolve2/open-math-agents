import OMAStatements.S_mo_412187

open OMA.S_mo_412187

namespace OMA.P_mo_412187
end OMA.P_mo_412187

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  refine ⟨fun f g => ?_, fun f g => ?_⟩
  · refine ⟨Iso.refl _, ?_, ?_⟩
    · simp [inward, outward, Span.comp]
    · simp [inward, outward, Span.comp]
  · refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩
    · simp [inward, outward, Span.comp]
    · simp [inward, outward, Span.comp]
