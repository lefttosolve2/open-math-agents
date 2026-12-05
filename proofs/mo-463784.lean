import OMAStatements.S_mo_463784

-- Problem: Simple Grothendieck-Riemann-Roch computation with relative Todd class
-- Upstream: formal-conjectures statements/mo-463784.lean:0 (declaration OMA.S_mo_463784.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_463784.main := by
      intros; linarith
