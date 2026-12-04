import OMAStatements.S_mo_286138

theorem OMA.solution : type_of% @OMA.S_mo_286138.main := by
  intro G _
  let φ : FreeGroup G →* G := FreeGroup.lift id
  have hs : Function.Surjective φ := fun g => ⟨FreeGroup.of g, by simp [φ]⟩
  exact ⟨FreeGroup G, inferInstance, inferInstance, φ.ker, inferInstance, inferInstance,
    ⟨QuotientGroup.quotientKerEquivOfSurjective φ hs⟩⟩
