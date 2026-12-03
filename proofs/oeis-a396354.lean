import OMAStatements.S_oeis_a396354

-- Problem: A396354: Number of unsatisfiable 3-SAT formulas with n variables and 4 clauses in the multiset clause model.
-- Upstream: formal-conjectures statements/oeis-a396354.lean:0 (declaration OMA.S_oeis_a396354.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a396354.main := by
  intro n _
  rfl
