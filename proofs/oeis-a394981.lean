import OMAStatements.S_oeis_a394981

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394981.main) := fun h => absurd (h 1 le_rfl rfl) (by decide)
