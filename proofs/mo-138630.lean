import OMAStatements.S_mo_138630

-- Problem: mo-138630
-- Upstream: formal-conjectures statements/mo-138630.lean (declaration OMA.S_mo_138630.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Clear denominators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu0 hu1
  have hu : u ≠ 0 := hu0.ne'
  have h1u : 1 - u ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    ring
