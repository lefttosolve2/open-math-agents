import OMAStatements.S_oeis_a261957

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261957.main) := fun h => by
  simpa using congrArg (PowerSeries.constantCoeff (R := ℤ)) h.2
