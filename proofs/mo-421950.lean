import OMAStatements.S_mo_421950

-- Problem: Deriving Sommerfeld radiation condition from limiting absorption principle
-- Upstream: formal-conjectures statements/mo-421950.lean:0 (declaration OMA.S_mo_421950.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_421950.main :=
  fun _ _ _ x' r => WeakDual.isCompact_closedBall x' r

