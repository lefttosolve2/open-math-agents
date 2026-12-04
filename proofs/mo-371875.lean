import OMAStatements.S_mo_371875
import Mathlib

-- Problem: mo-371875, if a commutes with b and with c then a commutes with b ∘ c
-- Upstream: formal-conjectures statements/mo-371875.lean:0 (declaration OMA.S_mo_371875.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c h1 h2
  funext x
  have e1 : b (a (c x)) = a (b (c x)) := congrFun h1 (c x)
  have e2 : a (c x) = c (a x) := congrFun h2 x
  show a (b (c x)) = b (c (a x))
  rw [← e1, e2]
