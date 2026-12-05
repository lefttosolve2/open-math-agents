import OMAStatements.S_mo_207929

-- Problem: Sparsifiers for 3-term arithmetic progressions
-- Upstream: formal-conjectures statements/mo-207929.lean:0 (declaration OMA.S_mo_207929.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
    intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
