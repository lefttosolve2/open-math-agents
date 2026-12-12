import OMAStatements.S_oeis_a353794
import Mathlib

-- Problem: oeis-a353794
-- Upstream: https://oeis.org/A353794
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353794.main) := by
  intro h
  apply h 0 Nat.zero_ne_one
  simp [OMA.S_oeis_a353794.a353793]
