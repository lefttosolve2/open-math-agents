import OMAStatements.S_mo_322153

-- Problem: Decomposition into irreducible of a representation of the wreath product $S_d \wr S_n$ (4)
-- Upstream: formal-conjectures statements/mo-322153.lean:0 (declaration OMA.S_mo_322153.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_322153.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
