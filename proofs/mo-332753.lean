import OMAStatements.S_mo_332753

-- Problem: mo-332753
-- Upstream: formal-conjectures statements/mo-332753.lean (declaration OMA.S_mo_332753.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332753.main := by
  decide +kernel
