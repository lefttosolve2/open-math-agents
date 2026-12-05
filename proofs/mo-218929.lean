import OMAStatements.S_mo_218929

-- Problem: Computations of some character sums/zeta function
-- Upstream: formal-conjectures statements/mo-218929.lean:0 (declaration OMA.S_mo_218929.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_218929.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
