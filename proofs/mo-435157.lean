import OMAStatements.S_mo_435157

open OMA.S_mo_435157

theorem OMA.solution : type_of% @OMA.S_mo_435157.main := by
  refine ⟨Empty, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · refine ⟨fun A => (Classical.choose A.nonempty).elim, ?_, ?_⟩
    · intro A _B
      exact (Classical.choose A.nonempty).elim
    · intro x
      exact x.elim
  · intro x
    exact x.elim
  · intro h
    let f : (∅ : Set PUnit) → Empty := fun a => a.property.elim
    have hf : LipschitzWith 1 f := by
      intro a _b
      exact a.property.elim
    obtain ⟨g, _, _⟩ := h PUnit (∅ : Set PUnit) f hf
    exact (g PUnit.unit).elim
