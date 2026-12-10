import OMAStatements.S_oeis_a147638
import Mathlib

-- Problem: oeis-a147638
-- Upstream: https://oeis.org/A147638
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := by
  intro h
  have h6 := (h 6).1.2.1
  revert h6
  decide
