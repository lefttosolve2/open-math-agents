import OMAStatements.S_mo_365299

-- Problem: Distance of two points in Grassmannian using Plücker coordinate
-- Upstream: formal-conjectures statements/mo-365299.lean:0 (declaration OMA.S_mo_365299.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_365299.main := by
    intros; nlinarith
