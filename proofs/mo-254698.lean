import OMAStatements.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun p => ?_⟩
  · dsimp [OMA.S_mo_254698.V, OMA.S_mo_254698.g1] at hp ⊢
    linear_combination hp
  · dsimp [OMA.S_mo_254698.V, OMA.S_mo_254698.g2] at hp ⊢
    linear_combination hp
  · dsimp [OMA.S_mo_254698.g1]
    ext <;> simp
