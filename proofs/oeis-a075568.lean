import OMAStatements.S_oeis_a075568

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075568.main) := fun h =>
  absurd ((h 16 (by decide) 18 (by decide)).2 (show 67 ∈ _ by decide)) (by decide)
