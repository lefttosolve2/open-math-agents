import OMAStatements.S_oeis_a398367

-- Problem: A398367: Values written by the walker in the trampled carousel process.
-- Upstream: formal-conjectures statements/oeis-a398367.lean:0 (declaration OMA.S_oeis_a398367.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- `OMA.S_oeis_a398367.a` is `ℕ`-valued by construction (`1` on a fixed finite set of
indices, `2` otherwise), so every term is at least `1`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a398367.main := by
  intro n
  unfold OMA.S_oeis_a398367.a
  split <;> omega
