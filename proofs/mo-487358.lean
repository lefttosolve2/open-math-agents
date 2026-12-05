import OMAStatements.S_mo_487358

open OMA.S_mo_487358 in
theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun _ => rfl, rfl⟩, ?_⟩
  rintro ⟨u | e, h⟩
  · cases h
  · exact e.elim
