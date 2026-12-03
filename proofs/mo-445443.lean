import OMAStatements.S_mo_445443

theorem OMA.solution : type_of% @OMA.S_mo_445443.main := by
  intro X Y Z _ _ _ f g h hf hg hh
  have he := hh.comp (hf.prodMap hg)
  exact ⟨he, isCompact_range he.continuous⟩
