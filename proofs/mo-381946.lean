import OMAStatements.S_mo_381946

theorem OMA.solution : type_of% @OMA.S_mo_381946.main := by
  exact fun _ I => IsNoetherian.noetherian I
