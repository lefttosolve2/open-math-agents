import OMAStatements.S_mo_446424

-- Problem: Distribution of square roots (mod m) on small intervals (with respect to m)
-- Upstream: formal-conjectures statements/mo-446424.lean:0 (declaration OMA.S_mo_446424.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_446424.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
