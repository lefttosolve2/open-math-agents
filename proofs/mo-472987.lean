import OMAStatements.S_mo_472987

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top, ?_, ?_⟩
  · intro Y f _
    exact ⟨f, ⟨continuous_top, rfl⟩, fun g hg => hg.2⟩
  · rw [@induced_id Bool (⊤ : TopologicalSpace Bool)]
    intro h
    have hop : @IsOpen Bool ⊤ {true} := by rw [h]; trivial
    rcases (TopologicalSpace.isOpen_top_iff _ |>.mp hop) with he | hu
    · have : true ∈ ({true} : Set Bool) := by simp
      simpa [he] using this
    · have : false ∈ ({true} : Set Bool) := by rw [hu]; trivial
      simpa using this
