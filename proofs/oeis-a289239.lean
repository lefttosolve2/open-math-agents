import OMAStatements.S_oeis_a289239

-- Compare the two sides directly at the existing counterexample n = 22.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289239.main) := fun h => absurd (h 22) (by decide +kernel)
