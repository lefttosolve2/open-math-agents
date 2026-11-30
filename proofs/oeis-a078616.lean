import OMAStatements.S_oeis_a078616

-- At n = 0: simp evaluates a 0 = 1 (empty product) and both one-counts to 0 (partitions of 0 have no parts).
open OMA.S_oeis_a078616 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078616.main) := fun h ↦ by
  simpa [a, A010815, onesOdd, onesEven] using h 0
