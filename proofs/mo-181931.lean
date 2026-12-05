import OMAStatements.S_mo_181931

-- Problem: mo-181931
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · rw [map_sub, map_add, hr, hr]
    ring
  · rw [map_sub, map_add, hd, hd]
    abel
  · rw [map_sub, map_add, hd, hd, add_sub_cancel_left, hdeg]
