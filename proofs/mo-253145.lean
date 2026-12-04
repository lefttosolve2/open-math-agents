import OMAStatements.S_mo_253145

-- Problem: Posets of uniform height 3
-- Upstream: formal-conjectures statements/mo-253145.lean:0 (declaration OMA.S_mo_253145.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_253145.main := by
      intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
