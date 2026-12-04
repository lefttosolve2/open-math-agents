import OMAStatements.S_mo_321550

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  rintro f hf ⟨C, hC⟩ z w
  have hb : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  exact hf.apply_eq_apply_of_bounded hb z w
