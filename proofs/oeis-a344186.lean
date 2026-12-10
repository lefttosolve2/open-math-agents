import OMAStatements.S_oeis_a344186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344186.main) :=
  fun h => absurd (h 5 2 1) (by decide)
