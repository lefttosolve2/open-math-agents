import OMAStatements.S_mo_393270

-- Problem: On a question relating integral equation:
-- Upstream: formal-conjectures statements/mo-393270.lean:0 (declaration OMA.S_mo_393270.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_393270.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
