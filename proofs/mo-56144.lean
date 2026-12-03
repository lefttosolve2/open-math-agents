import OMAStatements.S_mo_56144

-- Problem: Can we count primes in residue classes quickly?
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  exact fun q [NeZero q] a a_1 n => Nat.forall_exists_prime_gt_and_eq_mod a_1 n
