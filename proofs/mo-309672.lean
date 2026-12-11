import OMAStatements.S_mo_309672

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := fun a _ f _ _ _ _ =>
  ⟨(a + f a) / 2, by grind, by grind⟩
