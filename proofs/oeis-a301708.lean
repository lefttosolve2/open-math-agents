import OMAStatements.S_oeis_a301708

open OMA.S_oeis_a301708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) := fun h => by
  have := h 0
  simp [a] at this
