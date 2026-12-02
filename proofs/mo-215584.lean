import OMAStatements.S_mo_215584

theorem OMA.solution : type_of% @OMA.S_mo_215584.main :=
  fun _ _ hK hconv => closure_convexHull_extremePoints hK hconv
