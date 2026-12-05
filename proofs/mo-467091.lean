import OMAStatements.S_mo_467091

-- Problem: permutations of three elements counted by inversion number
-- Upstream: formal-conjectures statements/mo-467091.lean:0 (declaration OMA.S_mo_467091.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- A map from `Fin 3` to itself is one of twenty-seven functions, so the four inversion classes are
-- enumerated by the kernel.

theorem OMA.solution : type_of% @OMA.S_mo_467091.main := by
  decide
