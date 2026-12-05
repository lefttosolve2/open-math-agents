import OMAStatements.S_mo_181931

-- Problem: mo-181931
-- Upstream: formal-conjectures statements/mo-181931.lean (declaration OMA.S_mo_181931.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. v' = v + line(target) - line(det v): rank changes by 1 - 1, det becomes target, degree by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · simp [hr]
  · simp [hd]
  · simp [hd, hdeg]
