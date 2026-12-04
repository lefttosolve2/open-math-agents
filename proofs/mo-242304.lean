import OMAStatements.S_mo_242304
import Mathlib

-- Problem: mo-242304, a 0/1 matrix with distinct rows and distinct columns has m <= 2^n and n <= 2^m
-- Upstream: formal-conjectures statements/mo-242304.lean:0 (declaration OMA.S_mo_242304.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M hM hM'
  constructor
  · have h := Fintype.card_le_of_injective M hM
    simpa using h
  · have h := Fintype.card_le_of_injective (fun j i => M i j) hM'
    simpa using h
