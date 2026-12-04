import OMAStatements.S_mo_279695
import Mathlib

-- Problem: mo-279695, with c = (x^2+y^2)/(yP - xQ) one has (x(cQ) - y(cP))/(x^2+y^2) = -1
-- Upstream: formal-conjectures statements/mo-279695.lean:0 (declaration OMA.S_mo_279695.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  simp only
  rw [div_eq_iff h1]
  field_simp
  ring
