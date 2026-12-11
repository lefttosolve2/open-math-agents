import OMAStatements.S_mo_501760

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501760.main) := fun h => by
  refine absurd (h 4 (by decide) ![1, 1, 2, 3] ![2, 1, 3, 1] ![3, 1, 2, 1] ![1, 1, 3, 2] ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ <;> decide +kernel
