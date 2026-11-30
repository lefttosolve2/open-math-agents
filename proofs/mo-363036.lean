import OMAStatements.S_mo_363036

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  let X := Set.Icc (0 : ℤ) 1
  let f (x : X) : X := ⟨1 - x.val, by have hx := x.property; change 0 ≤ x.val ∧ x.val ≤ 1 at hx; exact ⟨by omega, by omega⟩⟩
  letI : Finite X := (Set.finite_Icc (a := (0 : ℤ)) (b := 1)).to_subtype
  haveI : DiscreteTopology X := Finite.instDiscreteTopology
  refine ⟨X, inferInstance, ⟨⟨0, by simp [X]⟩⟩, (Set.toFinite _).isCompact,
    f, continuous_of_discreteTopology, ?_⟩
  intro x h
  have he : 1 - x.val = x.val := congrArg Subtype.val h
  omega
