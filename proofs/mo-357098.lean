import OMAStatements.S_mo_357098

-- Problem: Upper bound for an exponential sum involving characters of a finite field
-- Upstream: formal-conjectures statements/mo-357098.lean:0 (declaration OMA.S_mo_357098.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := by
  intro F _ _ χ ψ hχ hψ
  exact gaussSum_mul_gaussSum_eq_card hχ hψ
