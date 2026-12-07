import OMAStatements.S_oeis_a007478

-- Problem: A007478: a(n) is the listed initial terms of the sequence
-- Upstream: formal-conjectures statements/oeis-a007478.lean (declaration OMA.S_oeis_a007478.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- The registered statement defines `a n` to be exactly the right-hand side.

theorem OMA.solution : type_of% @OMA.S_oeis_a007478.main := by
  intro n hn
  rfl
