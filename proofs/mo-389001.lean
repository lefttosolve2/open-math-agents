import OMAStatements.S_mo_389001
import Mathlib

-- Problem: mo-389001
-- Upstream: https://mathoverflow.net/questions/389001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.disproof : ¬ type_of% @OMA.S_mo_389001.main := by
  intro h
  obtain ⟨r, hr, -⟩ := h ∅ isCompact_empty
  exact hr
