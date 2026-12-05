import OMAStatements.S_mo_423566

-- Problem: Polynomial count varieties and affine paving (e.g., determinantal varieties)
-- Upstream: formal-conjectures statements/mo-423566.lean:0 (declaration OMA.S_mo_423566.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_423566.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
