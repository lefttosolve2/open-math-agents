import OMAStatements.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  refine ⟨fun p hp => ?_, fun p => ?_⟩
  · simp only [OMA.S_mo_254698.V, Set.mem_setOf_eq, OMA.S_mo_254698.g1, OMA.S_mo_254698.g2] at hp ⊢
    constructor <;> linear_combination hp
  · rcases p with ⟨x, y, z⟩
    simp [OMA.S_mo_254698.g1]
