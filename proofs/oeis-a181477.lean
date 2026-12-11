import OMAStatements.S_oeis_a181477

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181477.main) := fun h =>
  absurd (h 1 Nat.zero_lt_one) (by decide)
