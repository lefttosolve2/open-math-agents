import OMAStatements.S_oeis_a350417

-- Problem: A350417 (stacking squares), listed initial values
-- Upstream: formal-conjectures statements/oeis-a350417.lean:0 (declaration OMA.S_oeis_a350417.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- The statement defines a(n) as a lookup in the list of conjectured values, so the claim is a
-- finite computation. It says nothing about the stacking problem itself.

theorem OMA.solution : type_of% @OMA.S_oeis_a350417.main := by
  decide
