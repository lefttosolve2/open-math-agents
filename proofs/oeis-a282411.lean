import OMAStatements.S_oeis_a282411

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282411.main) :=
  fun H => absurd (H.2.1 5 (by norm_num)) (by decide)
