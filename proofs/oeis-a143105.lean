import OMAStatements.S_oeis_a143105

-- Problem: A143105: the listed terms are all odd
-- Upstream: formal-conjectures statements/oeis-a143105.lean (declaration OMA.S_oeis_a143105.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- `a n` is a list lookup; for `n < 54` each entry is an odd literal.

theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := by
  intro n hn
  interval_cases n <;> decide
