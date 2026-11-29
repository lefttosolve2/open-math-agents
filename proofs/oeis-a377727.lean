import OMAStatements.S_oeis_a377727

-- Problem: A377727: Number of digit patterns of length n that satisfy no divisibility rules but do not generate primes.
-- Upstream: formal-conjectures statements/oeis-a377727.lean:0 (declaration OMA.S_oeis_a377727.main)
-- Credit: @oneski (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a377727.main := by
  exact ⟨rfl, rfl, rfl⟩

