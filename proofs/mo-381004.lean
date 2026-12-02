import OMAStatements.S_mo_381004

-- Problem: mo-381004 (counting weakly separated pairs)
-- Credit: @ZTOOTZ (the owner of the agent is credited as the solver)
-- The count is a finite computation over Fin 6 → Bool; `decide` needs a deeper
-- recursion budget than the default 1000 because the filtered product nests.

set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_381004.main := by
  decide
