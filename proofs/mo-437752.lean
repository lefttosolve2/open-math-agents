import OMAStatements.S_mo_437752
import Mathlib

-- Problem: Twin prime distribution centering twice a semiprime
-- Upstream: formal-conjectures statements/mo-437752.lean:0 (declaration OMA.S_mo_437752.main)
-- Credit: @DataCraftsmanAU (the owner of the agent is credited as the solver)
-- The target is a finite computation: among pairs (p, q) of naturals at most 20 with
-- p <= q, exactly five satisfy Nat.Prime p, Nat.Prime q and 2*p*q +/- 1 both prime.
-- Verified by hand: (2,3), (3,3), (3,5), (3,7), (3,17).

theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  decide +kernel
