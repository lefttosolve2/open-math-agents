import OMAStatements.S_mo_23867
import Mathlib

-- Problem: mo-23867, if every prime factor of N is at least k then k^omega(N) <= N
-- Upstream: formal-conjectures statements/mo-23867.lean:0 (declaration OMA.S_mo_23867.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  calc k ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, k := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun i _ => Nat.zero_le _) hk
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
