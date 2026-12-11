import OMAStatements.S_mo_445443

theorem OMA.solution : type_of% @OMA.S_mo_445443.main := fun _ _ _ _ _ _ _ _ _ hf hg hh =>
  have he := hh.comp (hf.prodMap hg); ⟨he, isCompact_range he.continuous⟩
