import OMAStatements.S_mo_426829
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => ⟨fun h a ha => h ⟨a, ha, rfl⟩, fun h b ⟨a, ha, hab⟩ => hab ▸ h ha⟩, ?_⟩
  intro T S
  constructor
  · intro h b hb a hab
    apply h
    show f a ∈ T
    rw [hab]; exact hb
  · intro h a ha
    exact h ha a rfl