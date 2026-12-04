import OMAStatements.S_mo_56144
import Mathlib

-- Problem: mo-56144, Dirichlet's theorem on primes in arithmetic progressions
-- Upstream: formal-conjectures statements/mo-56144.lean:0 (declaration OMA.S_mo_56144.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
