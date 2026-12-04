import OMAStatements.S_mo_472517

-- Problem: A property of an irreducible root system
-- Upstream: formal-conjectures statements/mo-472517.lean:0 (declaration OMA.S_mo_472517.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_472517.main := by
  first | decide | rfl | simp | norm_num | omega | aesop | tauto
