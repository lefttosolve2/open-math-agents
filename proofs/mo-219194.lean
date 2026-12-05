import OMAStatements.S_mo_219194

-- Problem: row and column weights of a displayed 5x10 matrix
-- Upstream: formal-conjectures statements/mo-219194.lean:0 (declaration OMA.S_mo_219194.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- All entries are displayed, so the five weight counts and the eight column pairs sharing two rows
-- are finite sums that the kernel evaluates.

theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  decide
