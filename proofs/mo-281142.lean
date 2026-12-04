import OMAStatements.S_mo_281142

theorem OMA.solution : type_of% @OMA.S_mo_281142.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
