import OMAStatements.S_mo_491598

theorem OMA.solution : type_of% @OMA.S_mo_491598.main :=
  fun _ _ _ _ hs hconv => closure_convexHull_extremePoints hs hconv
