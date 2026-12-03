import OMAStatements.S_mo_286138

theorem OMA.solution : type_of% @OMA.S_mo_286138.main := by
  intro G _
  refine ⟨FreeGroup G, inferInstance, inferInstance, (FreeGroup.lift (MonoidHom.id G)).ker, inferInstance, inferInstance, ?_⟩
  refine ⟨QuotientGroup.quotientKerEquivOfSurjective _ ?_⟩
  intro g
  exact ⟨FreeGroup.of g, by simp⟩
