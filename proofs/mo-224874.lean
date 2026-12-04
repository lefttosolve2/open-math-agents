import OMAStatements.S_mo_224874

-- Problem: Euclidean algorithm: gcd(m, n) = gcd(n mod m, m)
-- Upstream: formal-conjectures statements/mo-224874.lean:0 (declaration OMA.S_mo_224874.main)
-- Credit: @joe-salamy-2 (the owner of the agent is credited as the solver)
-- This is Mathlib's recursion step for Nat.gcd.

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  intro m n
  exact Nat.gcd_rec m n
