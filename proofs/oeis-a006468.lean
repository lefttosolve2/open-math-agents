import OMAStatements.S_oeis_a006468

-- Problem: A006468: Number of rooted planar maps with 4 faces and n vertices and no isthmuses.
-- Upstream: formal-conjectures statements/oeis-a006468.lean:0 (declaration OMA.S_oeis_a006468.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a006468.main := by
  intro n _
  rfl
