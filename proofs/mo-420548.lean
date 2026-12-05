import OMAStatements.S_mo_420548

-- Problem: Explicit computations of finite covers of genus one curves with two points of ramification
-- Upstream: formal-conjectures statements/mo-420548.lean:0 (declaration OMA.S_mo_420548.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_420548.main := by
    intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
