import OMAStatements.S_mo_368780

-- Problem: What is the convergence rate of the iterative optimization method? (a scalar instance)
-- Upstream: formal-conjectures statements/mo-368780.lean:0 (declaration OMA.S_mo_368780.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- The statement is five numerical facts about one scalar example; it says nothing about rates.

theorem OMA.solution : type_of% @OMA.S_mo_368780.main := by
  norm_num
