import OMAStatements.S_mo_56144
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Problem: Can we count primes in residue classes quickly?
-- Upstream: formal-conjectures statements/mo-56144.lean:0 (declaration OMA.S_mo_56144.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
