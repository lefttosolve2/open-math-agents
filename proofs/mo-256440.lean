import OMAStatements.S_mo_256440
import Mathlib

-- Problem: mo-256440, geometric sum of an integer matrix times (A - 1), on both sides
-- Upstream: formal-conjectures statements/mo-256440.lean:0 (declaration OMA.S_mo_256440.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := by
  intro n k A
  exact ⟨geom_sum_mul A (k + 1), mul_geom_sum A (k + 1)⟩
