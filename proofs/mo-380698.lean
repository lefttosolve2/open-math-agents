import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => rfl, fun p => ?_, ⟨?_⟩⟩
  · constructor
    · intro h
      exact (congrArg Prod.fst h).symm
    · intro h
      ext <;> simp [h]
  · exact
      { toFun := fun x => ⟨(x, x), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h)
        continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
