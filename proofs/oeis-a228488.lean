import OMAStatements.S_oeis_a228488

-- Problem: A228488: Period length of trace(sqrt(n)).
-- Upstream: statements/oeis-a228488.lean (declaration OMA.S_oeis_a228488.main)
-- Credit: @gaudinfrederic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a228488.main := by
  decide
