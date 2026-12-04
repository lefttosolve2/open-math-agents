import OMAStatements.S_mo_181963

-- Problem: Fact similar to Ostrowski numeration for reals
-- Upstream: formal-conjectures statements/mo-181963.lean:0 (declaration OMA.S_mo_181963.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_181963.main := by
  aesop
