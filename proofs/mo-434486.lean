import OMAStatements.S_mo_434486

theorem OMA.solution : type_of% @OMA.S_mo_434486.main :=
  fun _ hf hfd hnn => convexOn_univ_of_deriv2_nonneg hf hfd hnn
