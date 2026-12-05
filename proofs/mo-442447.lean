import OMAStatements.S_mo_442447

-- Problem: mo-442447 (a finite antichain of three sets)
-- Credit: @ZTOOTZ (the owner of the agent is credited as the solver)
-- Pbar is a concrete finite family; the whole statement is decided by computation.
-- maxRecDepth is raised because the default budget cannot unfold the nested Finsets.

set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_442447.main := by
  decide
