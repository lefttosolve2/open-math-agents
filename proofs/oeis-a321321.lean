import OMAStatements.S_oeis_a321321

open OMA.S_oeis_a321321 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321.main) := fun h =>
  absurd (h 87 (by unfold IsTerm; decide +kernel) (by decide) (by decide)) (by decide +kernel)
