import OMAStatements.S_mo_150703

open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := by
  intro G _ _ _ _
  letI := IsTopologicalAddGroup.rightUniformSpace G
  letI : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  let C := Completion G
  let u : C ≃ᵤ Completion C := (Completion.UniformCompletion.completeEquivSelf (α := C)).symm
  have hu (x : C) : u x = Completion.toCompl x := by
    apply u.symm.injective
    rw [u.symm_apply_apply]
    exact (AbstractCompletion.compare_coe Completion.cPkg AbstractCompletion.ofComplete x).symm
  let e : C ≃+ Completion C :=
    { toEquiv := u.toEquiv
      map_add' := by
        intro x y
        change u (x + y) = u x + u y
        simp only [hu, map_add] }
  exact ⟨inferInstance, e, u.continuous, u.symm.continuous⟩
