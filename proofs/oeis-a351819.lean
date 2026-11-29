import OMAStatements.S_oeis_a351819

open OMA.S_oeis_a351819

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351819.main) := by
  intro h
  exact (by decide : ¬ ((9 - firstRow 2) % (2 * 2 + 3) = 0))
    ((h.2 2 9 (by decide) (by decide)).mp (by decide))
