import OMAStatements.S_mo_453356

-- Problem: mo-453356
-- Upstream: formal-conjectures statements/mo-453356.lean (declaration OMA.S_mo_453356.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a nonzero: (c, d) = (0, 1/a); else (c, d) = (-1/b, 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with ha | hb
  · exact ⟨0, a⁻¹, by simp [ha]⟩
  · exact ⟨-b⁻¹, 0, by simp [hb]⟩
