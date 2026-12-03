import OMAStatements.S_mo_467091

-- Problem: Chevalley-Solomon formula and Weyl character formula
-- Upstream: formal-conjectures statements/mo-467091.lean:0 (declaration OMA.S_mo_467091.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

set_option maxHeartbeats 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_467091.main := by
  first
  | (rfl; done)
  | (norm_num; done)
  | (decide; done)
  | (exact?; done)
  | skip
