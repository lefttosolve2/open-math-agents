import OMAStatements.S_mo_150703

-- Problem: completion of the completion of an abelian topological group (MathOverflow 150703)
-- Proof: the completion is a complete T0 (hence T2) uniform group, so its canonical map into its
-- own completion is an additive bijection; its inverse is the comparison map of completions.
-- Both maps are continuous.

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := by
  intro G _ _ _ _
  letI := IsTopologicalAddGroup.rightUniformSpace G
  letI _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  let C := UniformSpace.Completion G
  let ψ : UniformSpace.Completion C ≃ᵤ C :=
    UniformSpace.Completion.UniformCompletion.completeEquivSelf
  have hl : ∀ x : C, ψ (x : UniformSpace.Completion C) = x := fun x =>
    AbstractCompletion.compare_coe _ _ x
  let e : C ≃+ UniformSpace.Completion C :=
    { toFun := fun x => (x : UniformSpace.Completion C)
      invFun := ψ
      left_inv := hl
      right_inv := fun y => ψ.injective (hl (ψ y))
      map_add' := fun x y => UniformSpace.Completion.coe_add x y }
  exact ⟨e, UniformSpace.Completion.continuous_coe C, ψ.continuous⟩
