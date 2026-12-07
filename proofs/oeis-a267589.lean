import OMAStatements.S_oeis_a267589

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267589.main) := fun H =>
  absurd (H.1 5 (by omega)) (by decide +kernel)
