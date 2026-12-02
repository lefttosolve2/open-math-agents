import OMAStatements.S_oeis_a175425

-- Problem: A175425: The smallest number m which needs n iterations of the map x->A175420(x) to reach a single-digit number.
-- Upstream: formal-conjectures statements/oeis-a175425.lean:0 (declaration OMA.S_oeis_a175425.main)
-- Credit: @hamishll (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a175425.main := by
  intro n
  unfold OMA.S_oeis_a175425.a
  split_ifs <;> omega
