import OMAStatements.S_mo_224874
import Mathlib

-- Problem: mo-224874, the Euclidean step gcd m n = gcd (n mod m) m
-- Upstream: formal-conjectures statements/mo-224874.lean:0 (declaration OMA.S_mo_224874.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  intro m n
  exact Nat.gcd_rec m n
