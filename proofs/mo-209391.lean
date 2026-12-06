import OMAStatements.S_mo_209391

 theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  intro X _ _ _ D hD e
  have hr : Set.range (fun x : X => (e x : X)) = D := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  have hc : IsCompact D := by
    rw [← hr]
    exact isCompact_range (continuous_subtype_val.comp e.continuous)
  rw [← hc.isClosed.closure_eq]
  exact hD.closure_eq