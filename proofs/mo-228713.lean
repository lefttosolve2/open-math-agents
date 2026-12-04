import OMAStatements.S_mo_228713

-- Problem: Polynomials representing locally constant functions
-- Upstream: formal-conjectures statements/mo-228713.lean:0 (declaration OMA.S_mo_228713.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
    decide +kernel
