import OMAStatements.S_oeis_a327035

-- Problem: A327035: An unbounded sequence consisting solely of Fibonacci numbers with the property that for any four consecutive terms the maximum ter
-- Upstream: formal-conjectures statements/oeis-a327035.lean:0 (declaration OMA.S_oeis_a327035.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- `OMA.S_oeis_a327035.a` is `ℕ`-valued by construction (a prefix of naturals, then
`Nat.fib` values), so every term is nonnegative by `Nat.zero_le`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := by
  intro n
  exact Nat.zero_le _
