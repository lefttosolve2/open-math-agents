import OMAStatements.S_mo_228056

-- Problem: $0/1$ programming multiple quadratic constraints
-- Upstream: formal-conjectures statements/mo-228056.lean:0 (declaration OMA.S_mo_228056.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
      first | decide | rfl | simp | norm_num | omega | aesop | tauto
