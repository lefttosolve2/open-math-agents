import OMAStatements.S_oeis_a327035

-- Problem: A327035: An unbounded sequence consisting solely of Fibonacci numbers with the property that for any four consecutive terms the maximum ter
-- Upstream: formal-conjectures statements/oeis-a327035.lean:0 (declaration OMA.S_oeis_a327035.main)
-- Credit: @Asynonymous (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- The target states `0 ≤ a n` where `a : ℕ → ℕ`; this is `Nat.zero_le`.

theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := by
  intro n
  exact Nat.zero_le (OMA.S_oeis_a327035.a n)
