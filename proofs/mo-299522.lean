import OMAStatements.S_mo_299522

-- Problem: Constructing a graph with a given number of edges and a given triangle distribution
-- Upstream: formal-conjectures statements/mo-299522.lean:0 (declaration OMA.S_mo_299522.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
      decide +kernel
