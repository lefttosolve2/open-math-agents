import OMAStatements.S_mo_349386

/-!
A finite check: for each of the twelve ordered pairs of distinct edges of the square, one of the
sixteen two-colourings of its vertices is onto and is constant exactly along these two edges.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349386.main := by
  decide +kernel
