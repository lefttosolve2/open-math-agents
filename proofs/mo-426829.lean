import OMAStatements.S_mo_426829

open Set OMA.S_mo_426829

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun _ _ => image_subset_iff, fun T S => ?_⟩
  constructor
  · intro h b hb a ha
    apply h
    change f a ∈ T
    rwa [ha]
  · intro h a ha
    exact h ha a rfl
