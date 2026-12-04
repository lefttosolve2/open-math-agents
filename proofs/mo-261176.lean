import OMAStatements.S_mo_261176
import Mathlib

-- Problem: mo-261176, the monotone convergence theorem for lower Lebesgue integrals
-- Upstream: formal-conjectures statements/mo-261176.lean:0 (declaration OMA.S_mo_261176.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hmono
  exact MeasureTheory.lintegral_iSup hf hmono
