import OMAStatements.S_oeis_a115047

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115047.main) := fun h =>
  absurd (h 3 (by decide) (by decide)) (by rw [OMA.S_oeis_a115047.b]; simp)
