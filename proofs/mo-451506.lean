import OMAStatements.S_mo_451506
import Mathlib

-- Problem: mo-451506, a real number has a terminating continued fraction iff it is rational
-- Upstream: formal-conjectures statements/mo-451506.lean:0 (declaration OMA.S_mo_451506.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by
  intro v
  exact GenContFract.terminates_iff_rat v
