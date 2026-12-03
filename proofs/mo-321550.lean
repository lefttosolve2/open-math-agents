import OMAStatements.S_mo_321550

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf ⟨C, hC⟩ z w
  exact hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩) z w
