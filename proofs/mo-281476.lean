import OMAStatements.S_mo_281476

-- Problem: mo-281476
-- Upstream: formal-conjectures statements/mo-281476.lean (declaration OMA.S_mo_281476.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. starProjection of bot is 0 and of top is the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  refine ⟨?_, ?_⟩
  · rw [Submodule.starProjection_bot]; simp
  · rw [Submodule.starProjection_top]; simp
