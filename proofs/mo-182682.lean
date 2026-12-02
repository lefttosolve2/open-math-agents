import OMAStatements.S_mo_182682

theorem OMA.solution : type_of% @OMA.S_mo_182682.main := by
  intro f f' a b hab hf hfab hf'
  exact exists_hasDerivAt_eq_zero hab hf hfab hf'
