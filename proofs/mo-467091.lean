import OMAStatements.S_mo_467091

-- Problem: mo-467091
-- Upstream: formal-conjectures statements/mo-467091.lean (declaration OMA.S_mo_467091.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite count over maps Fin 3 -> Fin 3, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467091.main := by
  decide +kernel
