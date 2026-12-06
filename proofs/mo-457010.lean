import OMAStatements.S_mo_457010

-- Problem: Efficiently computing $\sum_k x^{k^2}$ modulo $p$
-- Upstream: formal-conjectures statements/mo-457010.lean:0 (declaration OMA.S_mo_457010.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
