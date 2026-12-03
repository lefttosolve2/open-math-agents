import OMAStatements.S_oeis_a336992

-- Problem: OEIS A336992, initial terms a(0), a(1), a(2)
-- Upstream: formal-conjectures statements/oeis-a336992.lean:0 (declaration OMA.S_oeis_a336992.main)
-- Credit: @zhiyushiguang (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a336992.main := by
  decide +kernel
