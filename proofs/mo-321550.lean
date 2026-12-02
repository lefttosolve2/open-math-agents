import OMAStatements.S_mo_321550

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  rintro f hf ⟨C, hC⟩
  apply hf.apply_eq_apply_of_bounded
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro y ⟨x, rfl⟩
  exact hC x
