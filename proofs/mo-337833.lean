import OMAStatements.S_mo_337833

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hspan _
  let q := Z₂.mkQ.comp f
  have hle : Submodule.span K (Set.range (Z₂.mkQ ∘ f ∘ i)) ≤ LinearMap.range q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact ⟨i u, rfl⟩
  apply LinearMap.range_eq_top.mp
  rw [hspan] at hle
  exact top_le_iff.mp hle
