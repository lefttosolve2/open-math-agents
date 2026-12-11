import OMAStatements.S_mo_283953

theorem OMA.solution : type_of% @OMA.S_mo_283953.main :=
  fun K _ _ => Field.exists_primitive_element ℚ K
