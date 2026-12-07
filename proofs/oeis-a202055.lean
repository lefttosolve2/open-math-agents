import OMAStatements.S_oeis_a202055

-- Problem: A202055: the listed values, as a finite case split
-- Upstream: formal-conjectures statements/oeis-a202055.lean (declaration OMA.S_oeis_a202055.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- The registered statement defines `a n` to be exactly the right-hand side.

theorem OMA.solution : type_of% @OMA.S_oeis_a202055.main := by
  intro n
  rfl
