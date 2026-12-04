import OMAStatements.S_mo_288056

-- Problem: Random Up-walk on Young's Lattice (the listed probabilities for n <= 4)
-- Upstream: formal-conjectures statements/mo-288056.lean:0 (declaration OMA.S_mo_288056.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- A finite computation with rational weights, evaluated by the kernel.

theorem OMA.solution : type_of% @OMA.S_mo_288056.main := by
  decide +kernel
