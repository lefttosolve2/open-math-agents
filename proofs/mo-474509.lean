import OMAStatements.S_mo_474509
import Mathlib

-- Problem: mo-474509, the Schroeder-Bernstein theorem
-- Upstream: formal-conjectures statements/mo-474509.lean:0 (declaration OMA.S_mo_474509.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
