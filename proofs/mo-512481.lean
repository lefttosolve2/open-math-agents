import OMAStatements.S_mo_512481

open OMA.S_mo_512481

theorem OMA.solution : type_of% @OMA.S_mo_512481.main := by
  intro E _ _
  let tX : TopologicalSpace (Set E) := ⊥
  have : DiscreteTopology (Set E) := ⟨rfl⟩
  refine ⟨Set E × E, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · let _ := TopologicalSpace.metrizableSpaceMetric (Set E × E)
    infer_instance
  · rintro ⟨s, e⟩
    have ho : IsOpen (Set.range (Prod.mk s : E → Set E × E)) := by
      have : Set.range (Prod.mk s : E → Set E × E) = {s} ×ˢ Set.univ := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [this]
      exact (isOpen_discrete _).prod isOpen_univ
    exact ⟨_, ho, ⟨e, rfl⟩, ⟨(isEmbedding_prodMkRight s).toHomeomorph.symm⟩⟩
  · rintro ⟨U, -, ⟨h⟩⟩
    have hinj : Function.Injective (fun s : Set E => (h (s, (0 : E)) : E)) := by
      intro s t hst
      have := h.injective (Subtype.ext hst)
      exact (Prod.ext_iff.mp this).1
    exact Function.cantor_injective _ hinj
