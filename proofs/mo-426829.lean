import OMAStatements.S_mo_426829

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ?_⟩
  constructor
  · intro h b hb a ha
    rw [← ha] at hb
    exact h hb
  · intro h a ha
    exact h ha a rfl
