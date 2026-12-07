import OMAStatements.S_mo_130830

-- Problem: mo-130830 (numeric identities for two sporadic configurations)
-- Upstream: formal-conjectures statements/mo-130830.lean (declaration OMA.S_mo_130830.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- Both sides are closed integer arithmetic.

theorem OMA.solution : type_of% @OMA.S_mo_130830.main := by
  norm_num
