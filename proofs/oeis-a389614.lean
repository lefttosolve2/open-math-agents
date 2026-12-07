import OMAStatements.S_oeis_a389614

-- Problem: A389614: the OEIS formula with m = floor(n/3)
-- Upstream: formal-conjectures statements/oeis-a389614.lean (declaration OMA.S_oeis_a389614.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- The registered statement defines `a n` to be exactly the right-hand side.

theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := by
  intro n
  rfl
